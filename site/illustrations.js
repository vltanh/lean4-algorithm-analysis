"use strict";

// The range and its buttons share one state, including when used by keyboard.
function drawExample(figure, {title, variable, min, max, value, draw}) {
  figure.innerHTML = `<figcaption>${title}</figcaption>
    <div class="diagram"></div>
    <div class="controls">
      <button type="button" aria-label="Decrease ${variable}">${icon("left")}</button>
      <label for="range">${variable} <output for="range"></output></label>
      <input type="range" id="range" min="${min}" max="${max}" value="${value}">
      <button type="button" aria-label="Increase ${variable}">${icon("right")}</button>
    </div>
    <div class="explanation" role="status"></div>`;
  const [previous, next] = figure.querySelectorAll("button");
  const slider = figure.querySelector("input");
  const update = () => {
    const v = slider.valueAsNumber;
    previous.disabled = v === min;
    next.disabled = v === max;
    const {image, detail} = draw(v);
    figure.querySelector("output").textContent = v;
    figure.querySelector(".diagram").innerHTML = image;
    figure.querySelector(".explanation").innerHTML = detail;
  };
  previous.onclick = () => { slider.stepDown(); update(); };
  next.onclick = () => { slider.stepUp(); update(); };
  slider.oninput = update;
  update();
}

// Edge lengths, heuristics and priorities are exact integer thousandths.
function diamondTrace() {
  const edges = [[[1,1002],[2,1000]], [[3,1000]], [[3,1000]], [[4,1001],[5,1000]],
    [[6,1000]], [[6,1000]], [[7,1000]], []];
  const h = [4994,3992,3999,2994,1993,1996,994,0];
  const g = Array(edges.length).fill(Infinity);
  const visits = Array(edges.length).fill(0);
  const priority = v => g[v] + h[v];
  const queue = [0];
  const snapshots = [];
  g[0] = 0;
  while (queue[0] !== 7) {
    const u = queue.shift();
    visits[u]++;
    const updates = [];
    for (const [v, length] of edges[u]) {
      const candidate = g[u] + length;
      if (candidate < g[v]) {
        updates.push({v, old: g[v], distance: candidate});
        g[v] = candidate;
        if (!queue.includes(v)) queue.push(v);
      }
    }
    queue.sort((a, b) => priority(a) - priority(b));
    snapshots.push({u, visits: [...visits], updates, queue: queue.map(v => [v, priority(v)])});
  }
  return {edges, snapshots};
}

function diamonds() {
  const names = "SABCDEFG";
  const coords = [[22,86],[80,30],[80,142],[143,86],[205,30],[205,142],[267,86],[334,86]];
  const {edges, snapshots} = diamondTrace();
  const print = v => (v / 1000).toFixed(3);
  const paths = edges.flatMap((out, i) => out.map(([j]) => {
    const [x, y] = coords[i], [x2, y2] = coords[j];
    const scale = 22 / Math.hypot(x2 - x, y2 - y);
    return `<path d="M${x} ${y} L${x2 - (x2-x)*scale} ${y2 - (y2-y)*scale}" marker-end="url(#arrow)"/>`;
  })).join("");
  return {
    title: "A* on two diamonds",
    variable: "Step", min: 1, max: snapshots.length, value: 6,
    draw(step) {
      const {u, visits, updates, queue} = snapshots[step-1];
      const nodes = coords.map(([x,y], v) => {
        const state = v === u ? "current" : visits[v] ? "visited" : "";
        return `<g class="${state}"><circle cx="${x}" cy="${y}" r="17"/>
          <text x="${x}" y="${y+6}">${names[v]}</text></g>`;
      }).join("");
      const action = visits[u] > 1 ? "Reopen" : "Expand";
      const changes = updates.map(({v, old, distance}) => {
        const from = Number.isFinite(old) ? ` drops from ${print(old)} to` : " gets";
        return `${names[v]}${from} ${print(distance)}.`;
      }).join(" ");
      const pending = queue.map(([v,f]) => `${names[v]} ${print(f)}`).join(" · ");
      return {
        image: `<svg class="diamonds" viewBox="0 0 356 171" role="img" aria-label="S branches through A or B to C. C branches through D or E to F. F leads to goal G. Current vertex ${names[u]}.">
          <defs><marker id="arrow" refX="6" refY="3" markerWidth="6" markerHeight="6" orient="auto">
            <path d="M0 0 L6 3 L0 6z" fill="var(--muted)"/></marker></defs>
          <g stroke="var(--muted)" stroke-width="1.6">${paths}</g>${nodes}
          <g class="lengths"><text x="24" y="32">1.002</text><text x="151" y="32">1.001</text></g>
          </svg>
          <p class="legend">Unmarked arcs cost 1. A filled circle marks the current vertex.</p>`,
        detail: `<p><strong>${action} ${names[u]}.</strong> ${changes}</p>
          <p class="numbers">Queue by priority<br>${pending}</p>
          <p>F has expanded ${visits[6] === 1 ? "once" : visits[6] + " times"}. ${step === snapshots.length ? "G wins next at the optimum 5." : ""}</p>`
      };
    }
  };
}

function sites() {
  function point(t) {
    const x = (t*t-1)/(t*t+1);
    return {x, y: 2*t/(t*t+1) + (1-x)/4};
  }
  const d2 = p => (p.x*p.x + p.y*p.y).toFixed(4);
  const marker = (x, y, label, color, dx, dy) => `<circle cx="${x}" cy="${y}" r="4.3" fill="${color}"/>
    <text x="${x+dx}" y="${y+dy}" fill="${color}">${label}</text>`;
  return {
    title: "How close is the box to the origin?",
    variable: "Index t", min: 2, max: 6, value: 2,
    draw(t) {
      const p = point(t), q = point(t+1), corner = {x:p.x, y:q.y};
      const X = x => 20 + 100*x;
      const Y = y => 136 - 100*y;
      // The inset keeps the box 100 units tall, with the same scale on both axes.
      const zoom = 1 / (p.y - q.y);
      const width = 100 * (q.x - p.x) * zoom;
      const left = 211 - width/2, right = 211 + width/2;
      const ox = left - 100*zoom*p.x, oy = 136 + 100*zoom*q.y;
      return {
        image: `<div class="box-figure">
          <svg viewBox="0 0 282 200" role="img" aria-label="The inset magnifies the box. Points P and Q lie just outside the unit circle. The closest corner C lies inside it.">
            <path d="M20 36a100 100 0 0 1 100 100H20Z" fill="var(--surface)"/>
            <path d="M20 36a100 100 0 0 1 100 100" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="5 3" fill="none"/>
            <path d="M20 21V136H130" stroke="var(--muted)" stroke-width="1.5" fill="none"/>
            <text x="5" y="153">0</text><text x="116" y="153">1</text><text x="3" y="41">1</text>
            <rect x="${X(p.x)}" y="${Y(p.y)}" width="${X(q.x)-X(p.x)}" height="${Y(q.y)-Y(p.y)}"
              stroke="var(--accent)" stroke-width="1.5" fill="var(--fill)"/>
            <path d="M20 136L${X(p.x)} ${Y(q.y)}" stroke="var(--brick)" stroke-width="1.6"/>
            <defs><clipPath id="inset"><rect x="141" y="6" width="140" height="160" rx="4"/></clipPath></defs>
            <g clip-path="url(#inset)">
              <circle cx="${ox}" cy="${oy}" r="${100*zoom}" fill="var(--surface)"/>
              <rect x="${left}" y="36" width="${width}" height="100" stroke="var(--accent)" stroke-width="1.6" fill="var(--fill)"/>
              <circle cx="${ox}" cy="${oy}" r="${100*zoom}" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="5 3" fill="none"/>
              <path d="M${ox} ${oy}L${left} 136" stroke="var(--brick)" stroke-width="1.6"/>
            </g>
            <rect x="141" y="6" width="140" height="160" rx="4" stroke="var(--stroke)" fill="none"/>
            ${marker(left,36,"P","var(--accent)",8,-6)}
            ${marker(right,136,"Q","var(--accent)",8,5)}
            ${marker(left,136,"C","var(--brick)",-18,-7)}
            <text x="67" y="191" text-anchor="middle">Full view</text>
            <text x="211" y="191" text-anchor="middle">Box ×${zoom.toFixed(1)}</text>
          </svg>
          <div class="readings"><strong>Squared distances</strong>
            <dl><dt>P</dt><dd>${d2(p)}</dd><dt>Q</dt><dd>${d2(q)}</dd>
            <dt class="corner">C</dt><dd>${d2(corner)}</dd></dl>
            <p class="legend">The dashed arc is the unit circle.</p>
          </div></div>`,
        detail: `<p>P and Q use indices ${t} and ${t+1}. Even with Q as the best known point, the search must keep the box because C is closer to the origin.</p>`
      };
    }
  };
}

function colors() {
  const line = (label, from, to) => {
    let values = "";
    for (let i = 0; i <= to; i++) {
      values += i < from ? "<span></span>" : `<span class="${i === 0 ? "special" : "key"}">${i}</span>`;
    }
    return `<div class="set"><strong>${label}</strong><div>${values}</div></div>`;
  };
  return {
    title: "Follow the key 0",
    variable: "Move", min: 1, max: 6, value: 3,
    draw(j) {
      return {
        image: line("Source", 0, 2*j-2) + line("Destination", 1, 2*j) + line("Union", 0, 2*j),
        detail: `<p><strong>${2*j-2} shared keys.</strong> The set holding 0 grows from ${2*j-1} to ${2*j+1} distinct keys.
          The merges have used ${1+j*(j+1)} input occurrences.</p>`
      };
    }
  };
}

function prices() {
  return {
    title: "Price the same job against both plans",
    variable: "Read price", min: 0, max: 10, value: 4,
    draw(u) {
      const v = 10 - u;
      const bar = (label, cost) => `<div class="bar-row"><span>${label}</span>
        <div><i style="width:${5*cost}%"></i></div><strong>${cost}</strong></div>`;
      return {
        image: `<p class="legend">One read costs ${u}. One write costs ${v}.</p>` +
          bar("Job", u+v) + bar("Two reads", 2*u) + bar("Two writes", 2*v),
        detail: `<p>The highest plan price is ${2*Math.max(u,v)}. The job ${u === v ? "ties both plans" : "costs less"}, yet neither plan covers both operations.</p>`
      };
    }
  };
}

function intercepts() {
  const m = 12, u = 8, g = 4;
  return {
    title: "Which intercepts use every round?",
    variable: "Terms", min: 1, max: 5, value: 2,
    draw(n) {
      let hits = 0, slots = "";
      for (let b = 0; b < m; b++) {
        let i = 0;
        while (i < n && (u*i+b)%m < m-g) i++;
        if (i < n) hits++;
        slots += `<span class="${i < n ? "hit" : ""}">${b}<b>${i < n ? "i="+i : "·"}</b></span>`;
      }
      return {
        image: `<p class="legend">Modulus 12, slope 8. Each intercept shows the first index i for which (8i + b) mod 12 reaches 8 or more.</p>
          <div class="intercepts">${slots}</div>`,
        detail: `<p><strong>${hits} of 12 intercepts</strong> take the longest run. ${n < 3 ?
          "Another term covers four more starting residues." : "The sequence of residues repeats every three terms."}</p>`
      };
    }
  };
}

const illustrations = {diamonds, sites, colors, prices, intercepts};
