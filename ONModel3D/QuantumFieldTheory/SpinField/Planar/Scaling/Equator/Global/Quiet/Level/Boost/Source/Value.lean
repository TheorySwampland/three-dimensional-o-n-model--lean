module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The step that was inserted first is at angle π, and the
last step is one mesh interval from the lower edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

open Critical MeasureTheory
open Recovery.Plane (space project)
variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}

def factors (V : ℕ → Field 2 → ℝ) (δ : ℝ) (i : ℕ) (w : Field 2) := exp (δ * V i w)

def start (δ : ℝ) : ℕ → List (ℝ × ℕ)
  | 0 => []
  | n+1 => start δ n ++ [((n:ℝ)*δ,n)]

def reverseAt (t : ℝ) (l : List (ℝ × ℕ)) := l.reverse.map fun p => (t-p.1,p.2)

theorem reverse_start (δ : ℝ) (n : ℕ) : reverseAt (n*δ) (start δ n) = trail δ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start,trail,← ih]
    simp only [reverseAt,shift,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons,List.map_map,Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left,zero_add]
    refine congrArg (_ :: ·) (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply,add_sub_right_comm]

theorem start_range (hd : 0 < δ) {p : ℝ × ℕ} (hp : p ∈ start δ n) :
    0 ≤ p.1 ∧ p.1 < n*δ := by
  induction n with
  | zero => simp [start] at hp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases List.mem_append.mp hp with h|h
    · exact ⟨(ih h).1,(ih h).2.trans (lt_add_of_pos_right _ hd)⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨mul_nonneg n.cast_nonneg hd.le,lt_add_of_pos_right _ hd⟩

theorem start_ordered (hd : 0 < δ) (hn : n*δ ≤ π) : Ordered (start δ n) := by
  refine ⟨fun p hp => ⟨(start_range hd hp).1,(start_range hd hp).2.le.trans hn⟩,?_⟩
  clear hn
  induction n with
  | zero => simp [start]
  | succ n ih =>
    refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (start_range hd hp).2.le

theorem angle_value (V : ℕ → Field 2 → ℝ) (δ : ℝ) (n : ℕ) (w : Field 2) :
    angleProduct (factors V δ) (start δ n) w =
      exp (δ * ∑ i ∈ Finset.range n, V i (tiltField (i*δ) w)) := by
  induction n with
  | zero => simp [start,angleProduct]
  | succ n ih =>
    rw [start,angleProduct_append,ih,Finset.sum_range_succ,mul_add,Real.exp_add,mul_comm]
    rfl

theorem trace_value (V : ℕ → Field 2 → ℝ)
    (hX : ∀ i, TraceAction M j b (factors V δ i))
    (hz : MemLp (fun w => exp (δ * ∑ i ∈ Finset.range n, V i (tiltField (i*δ) w))) 2 Q.toMeasure) :
    traceWord (c := fun _ => b) hX (start δ n) = j (expVector hz) := by
  refine congrArg j (congrArg (project Q) (Lp.ext ?_))
  filter_upwards [lift_ae (angleProduct_mem hX (start δ n)),lift_ae hz] with w h₁ h₂
  rw [h₁,h₂,angle_value]

theorem limited (V : ℕ → Field 2 → ℝ) (δ : ℝ) (n : ℕ) (w : Field 2) :
    (∑ i ∈ Finset.range n, V (min i n) (tiltField (i*δ) w)) =
      ∑ i ∈ Finset.range n, V i (tiltField (i*δ) w) :=
  Finset.sum_congr rfl fun _ hi => by rw [min_eq_left (Finset.mem_range.mp hi).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
