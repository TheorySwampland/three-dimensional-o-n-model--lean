module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The projected pressure converges almost everywhere when the opening
approaches its limiting value from below. Monotonicity and the exact
integral remove any requirement of continuity for infinite conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M K b : ℝ}

def tilt (b : ℝ) (n : ℕ) := b/4 * (1/((n:ℝ)+1))

theorem tilt_mem (hb : 0 < b) (n : ℕ) : tilt b n ∈ Ioc 0 (b/4) := by
  refine ⟨by unfold tilt; positivity,?_⟩
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (by positivity)))

theorem tilt_anti (hb : 0 < b) : Antitone (tilt b) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
    (add_le_add_left (Nat.cast_le.mpr hij) _)) (by positivity)

theorem tilt_zero (b : ℝ) : Tendsto (tilt b) atTop (𝓝 0) := by
  unfold tilt
  simpa only [mul_zero] using (tendsto_const_nhds (x := b / 4)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem sub_tilt_mem (hb : b ∈ Ioo 0 (π/2)) (n : ℕ) :
    b - tilt b n ∈ Ioo 0 (π/2) := by
  obtain ⟨h₁,h₂⟩ := tilt_mem hb.1 n
  exact ⟨by linarith only [h₂,hb.1],by linarith only [h₁,hb.2]⟩

private theorem projected_mass_limit (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : b ∈ Ioo 0 (π/2)) :
    Tendsto (fun n => ∫ p in Ioi 0, projected S b (b - tilt b n) p) atTop
      (𝓝 (∫ p in Ioi 0, Lo S b p)) := by
  have ht : Tendsto (fun n => b - tilt b n) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub (tilt_zero b)
  have hsin := (continuous_sin.tendsto b).comp ht
  have hcos := (continuous_cos.tendsto b).comp ht
  have h := (acute_sine hb).ne'
  have hl := ((tendsto_const_nhds (x := sin b)).div hsin h).inv₀ (div_ne_zero h h)
  have hr := ((tendsto_const_nhds (x := stripCeiling S / 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)).div hsin h
  rw [Near.mass hs hf he hK hh hb]
  simp_rw [projected_mass hs hf he hK hh hb (sub_tilt_mem hb _)]
  simpa only [Function.comp_def,Pi.div_apply,div_self h,inv_one,one_mul] using hl.mul hr

theorem projected_limit (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : b ∈ Ioo 0 (π/2)) :
    ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => projected S b (b - tilt b n) p) atTop (𝓝 (Lo S b p)) := by
  let g (n : ℕ) := projected S b (b - tilt b n)
  let f := fun p => ⨆ n, g n p
  have hm (n : ℕ) : Measurable (g n) :=
    (measurable_Lo S _).comp (measurable_id'.mul measurable_const)
  have hi := integrable_Lo hs.submod hs.site he hK hh (Ioo_subset_Ioc_self hb)
  have hu (p : ℝ) (hp : 0 < p) (n : ℕ) : g n p ≤ Lo S b p := by
    rw [← projected_self S hb]
    exact projected_mono hs hb hp (sub_tilt_mem hb n) hb (sub_le_self _ (tilt_mem hb.1 n).1.le)
  have ht (p : ℝ) (hp : 0 < p) : Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
    refine tendsto_atTop_ciSup (fun i j hij => ?_) ⟨Lo S b p,?_⟩
    · exact projected_mono hs hb hp (sub_tilt_mem hb i) (sub_tilt_mem hb j)
        (sub_le_sub_left (tilt_anti hb.1 hij) _)
    rintro _ ⟨n,rfl⟩
    exact hu p hp n
  have hle (p : ℝ) (hp : 0 < p) : |f p| ≤ Lo S b p := by
    apply le_of_tendsto (ht p hp).abs
    filter_upwards with n
    rw [abs_of_nonneg (show 0 ≤ g n p from Lo_nonneg hs.submod hs.site he _ _)]
    exact hu p hp n
  have hfi : IntegrableOn f (Ioi 0) := by
    refine hi.mono' (Measurable.iSup hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    rw [Real.norm_eq_abs]
    exact hle p hp
  have hil : Tendsto (fun n => ∫ p in Ioi 0, g n p) atTop (𝓝 (∫ p in Ioi 0, f p)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
      hi ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g n p from Lo_nonneg hs.submod hs.site he _ _)]
      exact hu p hp n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact ht p hp
  have hz : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] Lo S b - f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact sub_nonneg.mpr ((le_abs_self _).trans (hle p hp))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hz (hi.sub hfi)).mp (by
    simp only [Pi.sub_apply,integral_sub hi hfi]
    exact sub_eq_zero.mpr (tendsto_nhds_unique
      (projected_mass_limit hs hf he hK hh hb) hil))
  filter_upwards [hzero,ae_restrict_mem measurableSet_Ioi] with p hp hp'
  change Lo S b p - f p = 0 at hp
  rw [sub_eq_zero.mp hp]
  exact ht p hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
