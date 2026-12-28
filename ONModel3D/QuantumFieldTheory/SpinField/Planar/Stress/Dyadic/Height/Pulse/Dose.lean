module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum

/-! # From conditional information to the local variation

The test integrated on the original height table is measurable and
uniformly bounded. The information need only be majorized in the
successive one-dimensional dose integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I : Type} [Fintype I]

theorem scale_dose {B C : ℝ≥0∞} (hC : C ≠ ⊤) {L : List (Finset Site)}
    {F : Coefficient → ℝ≥0∞} (h : DoseBound B L F) :
    DoseBound (C * B) L (fun a => C * F a) := by
  induction L generalizing F with
  | nil => exact fun b => mul_le_mul_of_nonneg_left (h b) bot_le
  | cons S L ih =>
    intro i d hd
    have he : integrate i d (fun x => C * F x) = fun a => C * integrate i d F a :=
      funext fun _ => lintegral_const_mul' _ _ hC
    rw [he]
    exact ih (h i d hd)

theorem level_gap (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    {S : Profile → I × Fin 2 → Observable}
    (hS : ∀ u, Measurable fun p : Profile × SpinConfiguration 2 => S p.1 u p.2)
    (k : ℕ) (D : ℝ) (w : Point 2)
    {R : ℕ} {V : List (Finset Site)} (hV : ∀ U ∈ V, U.Nonempty)
    (hR : ∀ U ∈ V, ∃ z, ∀ i ∈ U, ‖Height.point k D i-z‖ ≤ (R : ℝ))
    {B : ℝ≥0∞}
    (hb : DoseBound B (V.map (selected k D w)) (fun a =>
      let x := fun i => Height.Minimum.observe a (Height.point k D i - w)
      information c L (S x) (slice_signal hS x) v J)) :
    ENNReal.ofReal ((∫ η, meanGap c L (S (Height.level k D (w,η)))
      (slice_signal hS _) v J ∂Height.uniform)^2) ≤ price R ^ V.length * (2 * B) := by
  let M (x : Profile) := meanGap c L (S x) (slice_signal hS x) v J
  have hm : Test M 2 := meanGap_test c L v J hS
  have hu : Measurable (fun η => Height.level k D (w,η)) :=
    Measurable.of_eval fun i => (Height.measurable_level k D i).comp measurable_prodMk_left
  refine (second_mean (μ := Height.uniform) (hm.comp hu)).trans ?_
  have hf : Measurable (fun x => ENNReal.ofReal (M x ^ 2)) := (hm.1.pow_const 2).ennreal_ofReal
  refine fixed_offset k D w hV hR hf ?_
  refine dose_mono ?_ (scale_dose (C := 2) (by norm_num) hb)
  intro a
  let x := fun i => Height.Minimum.observe a (Height.point k D i - w)
  exact meanGap_square c L (S x) (slice_signal hS x) v J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
