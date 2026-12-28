module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity.Radius

/-! It suffices to test one real ball of radius n/4 on the reciprocal
integer sequence. Rounding enlarges the ball in the comparison step.
The observable changes on the same spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus}
    {hS : IsRawField S} {f : RealTest}

def Integer (A : Annulus) (ν : State) {S : LatticeFamily} (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), Tendsto u atTop atTop →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      Gram ν 1 (u i) (sample ν hS f (reciprocal (u i) (hu i)) (A.inner 1 m))
        (Real.sqrt (1+δ)) δ

theorem Integer.probe (h : Integer A ν hS f Q)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0) : Probe A ν hS f Q := by
  intro a ha hl ε hε
  have hp : 1 < Real.sqrt (1+ε) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (show (1:ℝ) < 1+ε by linarith only [hε])
  let δ := min (ε/2) ((Real.sqrt (1+ε) - 1)/2)
  have hd : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hp))
  have hb := rounded_limit hν hS hf ha hl
  filter_upwards [h _ (fun _ => meshRadius_pos _) (meshRadius_tendsto ha) hb δ hd] with m hm
  have ht := read_rounded hν hf ha hl hS (A.inner 1 m)
  filter_upwards [hm,ha.eventually_le_const zero_lt_one,ht.eventually_lt_const hd] with i hi hle hu
  have hr : width 1 (meshRadius (a i)) ≤ width (a i).val⁻¹ 1 := by
    simp only [width,one_mul,Nat.cast_one,mul_one]
    rw [← one_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (a i).property).mpr
      (meshRadius_mul_le_one hle)) (by norm_num)
  refine stable hν hε hd (by linarith only [show δ ≤ ε/2 from min_le_left _ _])
    (by linarith only [show δ ≤ (Real.sqrt (1+ε) - 1)/2 from min_le_right _ _]) ?_
    (enlarge hν hr hi)
  rw [norm_sub_rev]
  exact hu.le

theorem probe_iff_integer (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0) :
    Probe A ν hS f Q ↔ Integer A ν hS f Q := by
  refine ⟨fun h u hu ht hc δ hd => ?_,fun h => h.probe hν hf⟩
  have ha : Vanishing (fun i => reciprocal (u i) (hu i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  simpa only [Gram,width,reciprocal,inv_inv,Nat.cast_one,mul_one,one_mul] using
    h _ ha hc.1 δ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
