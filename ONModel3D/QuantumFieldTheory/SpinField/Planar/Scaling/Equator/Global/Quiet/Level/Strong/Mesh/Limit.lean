module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Narrow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! Approximating the pole by sufficiently fine meshes costs at most
the last-arm price, simultaneously on every coarser dyadic mesh.
Thus only the pole needs a separate strong-source estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight patch)
open Loop.Ratio (radius)
open Loop.Time
open Physical (poleValue)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {η : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {Δ : ℝ}

def SmallPole (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ B : ℝ × ℝ → ℝ,
    Integrable (fun z => η z * B z) ∧ (∫ z, η z * B z) ≤ ε ∧
    ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      (info (ξ T) (placed (planeNet G.net) (orbit z)) (Physical.outer (radius z))
        (Physical.inner (radius z))).toReal ≤ B z

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G τ V)

include q in
theorem SmallPole.cost (hs : SmallPole η G ξ F Δ) (h : Narrow G ξ F Δ)
    (hΔ : Δ < 3) (hx : ∀ T, ‖ξ T‖ = 1)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T in atTop,
      Integrable (fun z => η z * poleValue (ξ T) (placed (planeNet G.net) (orbit z)) (radius z)) ∧
      |∫ z, η z * poleValue (ξ T) (placed (planeNet G.net) (orbit z)) (radius z)| ≤ ε := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [hs _ hp,h.pole_estimates hΔ hp] with T hB hT
  obtain ⟨B,hi,hm,hb⟩ := hB
  let f := fun z => poleValue (ξ T) (placed (planeNet G.net) (orbit z)) (radius z)
  have hz (z : ℝ × ℝ) (hp : z ∉ patch) : η z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (hη h)
  have hg : Measurable fun z => η z * f z := by
    apply measurable_of_restrict_of_restrict_compl
      (show MeasurableSet patch from measurableSet_Ioo.prod measurableSet_Ioo)
    · exact (hw.smooth.continuous.measurable.comp measurable_subtypeVal).mul
        (Read.measurable_pole (hx T) ⟨q.planar,q.circles⟩)
    have hu : (patchᶜ).domRestrict (fun z => η z * f z) = fun _ => 0 := by
      funext z
      rw [Set.domRestrict_apply,hz z z.property,zero_mul]
    rw [hu]
    exact measurable_const
  have hv : Integrable fun z => η z * (ε/3 + ε/3) :=
    (hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact).mul_const _
  have hle : ∀ᵐ z : ℝ × ℝ, ‖η z * f z‖ ≤ η z * (ε/3+ε/3) + η z * B z := by
    filter_upwards [hb,Refined.Dual.hull_exact q] with z hu he'
    by_cases h' : z ∈ patch
    · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ η z from hn z),Real.norm_eq_abs,← mul_add]
      exact mul_le_mul_of_nonneg_left (hT.pole_bound (hx T) q.planar h' le_rfl (by norm_num)
        le_rfl (he' h') (hu h')) (hn z)
    simp [hz z h']
  have hfi := (hv.add hi).mono' hg.aestronglyMeasurable hle
  refine ⟨hfi,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hfi.norm (hv.add hi) hle).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hv hi,integral_mul_const,hw.mass]
  linarith only [hm]

include q in
theorem SmallPole.integrable (hs : SmallPole η G ξ F Δ) (h : Narrow G ξ F Δ)
    (hΔ : Δ < 3) (hx : ∀ T, ‖ξ T‖ = 1)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) :
    Tip.Pole η G ξ F Δ :=
  (hs.cost q h hΔ hx hw hη hn 1 zero_lt_one).mono fun _ h => h.1

include q in
theorem SmallPole.strong (hs : SmallPole η G ξ F Δ) (h : Narrow G ξ F Δ)
    (hl : Tip.Late η G ξ F Δ) (hΔ : Δ < 3) (hv : ∀ T, Vacuum (ξ T)) (hr : Turns G ξ F Δ)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) : Level.Strong η G ξ F Δ := by
  refine .of_forall fun j => Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ε/3 := by positivity
  filter_upwards [hs.cost q h hΔ (fun T => (hv T).unit) hw hη hn _ hp,
    hl (ε/3/(2*π)) (by positivity)] with T hT hi
  obtain ⟨i,hi',hji⟩ := (hi.and_eventually (eventually_ge_atTop j)).exists
  have ha := hi'.distance (hv T) ⟨q.planar,q.circles⟩ (hr T) hw hη hn hT.1 hji
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at ha
  rw [Real.dist_eq,sub_zero]
  obtain ⟨hu,hv'⟩ := abs_le.mp hT.2
  exact abs_lt.mpr ⟨by linarith only [ha.2,hu,he],by linarith only [ha.1,hv',he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
