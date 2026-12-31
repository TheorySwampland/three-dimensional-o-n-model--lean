module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A staircase of insertions at a common angular spacing.
The final observer occupies the last slot, alongside the first
source insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type} {δ a s : ℝ} {n i : ℕ}

def trail (δ : ℝ) : ℕ → List (ℝ × ℕ)
  | 0 => []
  | i+1 => shift δ ((0,i) :: trail δ i)

def tag (l : List (ℝ × ι)) : List (ℝ × Option ι) :=
  l.map fun p => (p.1,some p.2)

def run (δ : ℝ) (i : ℕ) : List (ℝ × Option ℕ) :=
  tag (trail δ i) ++ [((i:ℝ)*δ,none)]

theorem tag_ordered {l : List (ℝ × ι)} (hl : Ordered l) : Ordered (tag l) := by
  refine ⟨fun p hp => ?_,List.pairwise_map.mpr hl.2⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hl.1 _ hq

theorem run_next (δ : ℝ) (i : ℕ) :
    run δ (i+1) = shift δ ((0,some i) :: run δ i) := by
  simp only [run,trail,tag,shift,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rfl

theorem trail_range (hd : 0 ≤ δ) {p : ℝ × ℕ} (hp : p ∈ trail δ i) :
    0 ≤ p.1 ∧ p.1 ≤ i*δ := by
  induction i generalizing p with
  | zero => simp [trail] at hp
  | succ i ih =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simp only [Nat.cast_succ,add_mul,one_mul]
    rcases List.mem_cons.mp hq with rfl|hq
    · simp only [zero_add]
      exact ⟨hd,le_add_of_nonneg_left (by positivity)⟩
    exact ⟨add_nonneg (ih hq).1 hd,add_le_add_left (ih hq).2 _⟩

theorem trail_ordered (hd : 0 ≤ δ) (hn : i*δ ≤ π) : Ordered (trail δ i) := by
  induction i with
  | zero => simp [trail,Ordered]
  | succ i ih =>
    have he : ((i:ℝ)+1)*δ = i*δ+δ := by ring
    rw [Nat.cast_succ,he] at hn
    have h₁ := ih (by linarith)
    have h₂ : Ordered ((0,i)::trail δ i) := by
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun _ hp => (h₁.1 _ hp).1,h₁.2⟩⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨le_rfl,pi_pos.le⟩
      exact h₁.1 p hp
    refine h₂.shift fun p hp => ?_
    have hr := trail_range (i := i+1) (p := (p.1+δ,p.2)) hd
      (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [Nat.cast_succ,he] at hr
    exact ⟨hr.1,hr.2.trans hn⟩

theorem run_range (hd : 0 ≤ δ) {p : ℝ × Option ℕ} (hp : p ∈ run δ i) :
    0 ≤ p.1 ∧ p.1 ≤ i*δ := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact trail_range hd hq
  obtain rfl := List.mem_singleton.mp h
  exact ⟨by dsimp; positivity,le_rfl⟩

theorem run_ordered (hd : 0 ≤ δ) (hn : i*δ ≤ π) : Ordered (run δ i) := by
  refine ⟨fun p hp => ⟨(run_range hd hp).1,(run_range hd hp).2.trans hn⟩,
    List.pairwise_append.mpr ⟨(tag_ordered (trail_ordered hd hn)).2,by simp,?_⟩⟩
  intro p hp q hq
  obtain rfl := List.mem_singleton.mp hq
  exact (run_range (i := i) hd (List.mem_append_left _ hp)).2

theorem launch (hd : 0 ≤ δ) (hn : i*δ ≤ π) :
    Ordered ((0,some i) :: run δ i) := by
  have h := run_ordered hd hn
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun _ hp => (h.1 _ hp).1,h.2⟩⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨le_rfl,pi_pos.le⟩
  exact h.1 _ hp

theorem extended (hd : 0 ≤ δ) (hn : i*δ ≤ π) :
    Ordered (shift (π-i*δ) ((0,some i) :: run δ i)) := by
  refine (launch hd hn).shift fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl|hp
  · simp only [zero_add,mem_Icc]
    exact ⟨sub_nonneg.mpr hn,sub_le_self _ (by positivity)⟩
  obtain ⟨h₁,h₂⟩ := run_range hd hp
  exact ⟨add_nonneg h₁ (sub_nonneg.mpr hn),by linarith⟩

theorem trail_length (δ : ℝ) (i : ℕ) : (trail δ i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [trail,shift,ih]

theorem trail_end (δ : ℝ) (i : ℕ) :
    trail δ (i+1) = (trail δ i).map (fun p => (p.1,p.2+1)) ++ [(((i:ℝ)+1)*δ,0)] := by
  induction i with
  | zero => simp [trail,shift]
  | succ i ih =>
    conv_lhs => rw [trail,ih]
    conv_rhs => rw [trail]
    simp only [shift,List.map_append,List.map_cons,List.map_nil,List.map_map,List.cons_append,
      Nat.cast_succ,add_mul,one_mul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
