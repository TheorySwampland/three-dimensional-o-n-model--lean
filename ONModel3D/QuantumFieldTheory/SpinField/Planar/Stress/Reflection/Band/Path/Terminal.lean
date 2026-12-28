module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Action

/-! Terminal cost when the marked source reaches a prescribed endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

theorem sum_nonneg (M : Model Ω S T) (hp : Legal S T p) (l : Requests Ω) :
    0 ≤ sum M p l :=
  integral_nonneg fun u => (graph M).partition_nonneg
    ((graph M).rates_nonneg (rate_nonneg M) (fun y => (hp.input u y).1)) l

theorem terminal_mark (M : Model Ω S T) (p : Node Ω → ℝ) {x : Node Ω}
    (hx : x.2.val ∈ S ∪ T) (z : Node Ω) (l : Requests Ω) :
    source M (rate M) x z l p = p x * sum M p ((x,z) :: l) := by
  unfold source sum avg Network.marked
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [angle, ite_eq_left hx, mul_one]

theorem terminal_eq (M : Model Ω S T) (p : Node Ω → ℝ) {x : Node Ω}
    (hx : x.2.val ∈ S ∪ T) :
    source M (rate M) x x [] p = p x * sum M p [] := by
  unfold source sum avg
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Network.terminal, angle, ite_eq_left hx, mul_one]

theorem terminal_le (M : Model Ω S T) (hp : Legal S T p) {x : Node Ω}
    (hx : x.2.val ∈ S ∪ T) {l : Requests Ω} {c : ℝ} (h : sum M p l ≤ c * sum M p []) :
    source M (rate M) x x l p ≤ c * source M (rate M) x x [] p := by
  have hl : sum M p ((x,x) :: l) ≤ sum M p l := by
    unfold sum
    apply avg_mono hp
    · exact ((graph M).continuous_partition _).comp ((graph M).continuous_rates _)
    · exact ((graph M).continuous_partition _).comp ((graph M).continuous_rates _)
    · intro u hu _
      exact (graph M).partition_le (rate_nonneg M) u hu
        (fun _ h' => (Network.pairs_cons.mp h').2.2)
  rw [terminal_mark M p hx, terminal_eq M p hx, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hl.trans h) (hp.bound x).1

theorem sum_eq_zero (M : Model Ω S T) {x z : Node Ω}
    (hne : x ≠ z) (hx : p x = 0) (l : Requests Ω) :
    sum M p ((x,z) :: l) = 0 := by
  unfold sum avg
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun u => ?_
  let v := fun y => p y * angle S T u y
  have hv : Function.update v x 0 = v := by
    have hh : v x = 0 := by simp [v, hx]
    rw [← hh, Function.update_eq_self]
  have ht := (graph M).zero_start hne l (rate M) v
  rw [hv] at ht
  exact ht

theorem unmark (M : Model Ω S T) (hp : Legal S T p) {x z : Node Ω}
    (hx : x.2.val ∈ S ∪ T) (hne : x ≠ z) (l : Requests Ω) {c : ℝ}
    (h : source M (rate M) x z l p ≤ c * source M (rate M) x z [] p) :
    sum M p ((x,z) :: l) ≤ c * sum M p [(x,z)] := by
  rcases (hp.bound x).1.eq_or_lt with he | hpos
  · rw [sum_eq_zero M hne he.symm, sum_eq_zero M hne he.symm, mul_zero]
  rw [terminal_mark M p hx, terminal_mark M p hx, mul_left_comm c] at h
  exact le_of_mul_le_mul_left h hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
