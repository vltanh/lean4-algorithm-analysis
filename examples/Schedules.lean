module
public import AlgorithmAnalysis.DynamicProgramming.Attendance
public import AlgorithmAnalysis.DynamicProgramming.Rooms
public import AlgorithmAnalysis.Graphs.Paths.Topological
public meta import AlgorithmAnalysis.DynamicProgramming.Attendance
public meta import AlgorithmAnalysis.DynamicProgramming.Rooms
public meta import AlgorithmAnalysis.Graphs.Paths.Topological

/-! # Scheduling rooms and scheduling dependencies -/
@[expose] public section
namespace Workshop
open AlgorithmAnalysis

abbrev Booking := ℕ × ℕ

/-- Bookings in finish order. A room may be reused at the previous finish time. -/
def requests : List Booking := [(1, 3), (0, 4), (3, 5), (4, 6), (5, 7)]

def single := Scheduling.greedy Prod.fst Prod.snd 0 requests
def allRooms := Rooms.schedule Prod.fst Prod.snd requests
#eval single
#eval allRooms
#guard single.value == [(1, 3), (3, 5), (5, 7)]
#guard allRooms.value.length == 2
#guard Rooms.depth Prod.fst Prod.snd requests 3 == 2

/-- Test a proposed assignment against a lower bound on the room count. -/
theorem at_least_two (plan : Rooms.Schedule Booking)
    (valid : Rooms.Valid Prod.fst Prod.snd requests plan) : 2 ≤ plan.length := by
  exact Rooms.depth_bound Prod.fst Prod.snd valid 3

/- Peak occupancy uses half-open intervals. A departure at time 2
frees a room for the arrival at 2. Empty bookings occupy no room. -/
#guard (Attendance.solve Prod.fst Prod.snd [(0,2),(2,4),(3,3)]).value == 1
#guard (Attendance.solve Prod.fst Prod.snd [(1,3),(2,3),(1,2),(2,2)]).value == 2
#guard (Attendance.solve id Nat.succ (Attendance.times 1 7)).cost == 13
#guard (Attendance.solve id Nat.succ []).cost == 0

#guard (Attendance.solve Prod.fst Prod.snd requests).value == allRooms.value.length

theorem peak_rooms (xs : List Booking) (positive : ∀ j ∈ xs, j.1 < j.2) :
    (Attendance.solve Prod.fst Prod.snd xs).value =
      (Rooms.schedule Prod.fst Prod.snd xs).value.length :=
  Attendance.room_count Prod.fst Prod.snd xs positive

/- For flexible start times the input gives dependencies and durations instead.
Jobs 1 and 2 both depend on job 0. Job 3 must wait for both. -/
open Topological

def parents : Incoming
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]
  | _ => []

def duration (i : ℕ) := (#[2, 4, 3, 2] : Array ℕ)[i]?.getD 0

#eval count parents 0 4
#eval criticalPath parents duration 4
#eval makespan parents duration 4
#guard (count parents 0 4).value.toList == [1, 1, 1, 2]
#guard (criticalPath parents duration 4).value.toList == [2, 6, 5, 8]
#guard (makespan parents duration 4).value == 8
#guard (makespan parents duration 4).cost == 12

theorem too_soon :
    ¬ ∃ v : Vector ℕ 4, Feasible parents duration v ∧ ∀ i : Fin 4, v[i.val] ≤ 7 := by
  rw [← (makespan_spec parents duration 4).2 7]
  decide

end Workshop
