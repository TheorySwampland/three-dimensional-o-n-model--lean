module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Observation
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.PiSystem

/-! Positive sets of bounded continuous exterior observations form
a generating pi-system for the sigma algebra of linear probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Outside

open Critical Filter MeasureTheory Set MeasurableSpace
open scoped Topology

variable {r : Spacing} {F : Test}

def cuts (r : Spacing) : Set (Set (Field 2)) :=
  {E | ∃ F : Test, Outside r F ∧ E = {ω | 0 < F ω}}

theorem cuts_pi (r : Spacing) : IsPiSystem (cuts r) := by
  rintro _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩ _
  refine ⟨F ⊓ G,fun ω η h => ?_,?_⟩
  · change min (F ω) (G ω) = min (F η) (G η)
    rw [hF ω η h,hG ω η h]
  ext ω
  change (0 < F ω ∧ 0 < G ω) ↔ 0 < min (F ω) (G ω)
  exact lt_min_iff.symm

def cap (f : Field 2 → ℝ) (hf : Continuous f) : Test :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => min 1 (max 0 (f ω)))
    (continuous_const.min (continuous_const.max hf)) 1 fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _

theorem generated (r : Spacing) : exteriorSigma r = generateFrom (cuts r) := by
  apply le_antisymm
  · refine iSup_le fun g => measurable_iff_comap_le.mp ?_
    refine measurable_of_Ioi (mδ := generateFrom (cuts r)) fun t => measurableSet_generateFrom ?_
    let h : Continuous (fun ω : Field 2 => ω g.val - t) :=
      (continuous_eval_const _).sub continuous_const
    refine ⟨cap _ h,fun ω η he => ?_,?_⟩
    · change min 1 (max 0 (ω g.val - t)) = min 1 (max 0 (η g.val - t))
      rw [he g]
    ext ω
    change t < ω g.val ↔ 0 < min 1 (max 0 (ω g.val - t))
    simp only [lt_min_iff,lt_max_iff,zero_lt_one,true_and,lt_self_iff_false,false_or,
      sub_pos]
  refine generateFrom_le ?_
  rintro _ ⟨F,hF,rfl⟩
  exact hF.measurable measurableSet_Ioi

def ramp (F : Test) (n : ℕ) : Test :=
  cap (fun ω => (n:ℝ) * F ω) (continuous_const.mul F.continuous)

theorem ramp_outside (h : Outside r F) (n : ℕ) : Outside r (ramp F n) := by
  intro ω η he
  change min 1 (max 0 ((n:ℝ) * F ω)) = min 1 (max 0 ((n:ℝ) * F η))
  rw [h ω η he]

theorem ramp_bound (F : Test) (n : ℕ) (ω : Field 2) : ‖ramp F n ω‖ ≤ 1 := by
  change ‖min 1 (max 0 ((n:ℝ) * F ω))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

theorem ramp_eventually (F : Test) (ω : Field 2) :
    ∀ᶠ n in atTop, ramp F n ω = if 0 < F ω then 1 else 0 := by
  by_cases hh : 0 < F ω
  · rw [ite_eq_left hh]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / F ω)]
      with n hn
    exact min_eq_left (((div_le_iff₀ hh).mp hn).trans (le_max_right _ _))
  rw [ite_eq_right hh]
  exact Eventually.of_forall fun n =>
    (congrArg (min (1:ℝ)) (max_eq_left (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg n) (not_lt.mp hh)))).trans (min_eq_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Outside
end
