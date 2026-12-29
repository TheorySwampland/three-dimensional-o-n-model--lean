module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Digit
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Martingale.Convergence

/-! Every bounded test on a finite spin window is an L¹ limit of bounded digit tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy (readPattern)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ENNReal Topology

set_option maxHeartbeats 700000 in
theorem approximate (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    {F : SpinConfiguration 2 → ℝ} (hF : Measurable F) (hdep : DependsOn F (A : Set Site))
    {C η : ℝ} (hC : 0 ≤ C) (hb : ∀ σ, |F σ| ≤ C) (hη : 0 < η) :
    ∀ᶠ k in atTop, ∃ f : UniqueCFT.Entropy.Pattern (bits k A) → ℝ, (∀ w, |f w| ≤ C) ∧
      (∫ σ, |F σ - f (readPattern (bits k A) (word σ))| ∂ν.toMeasure) ≤ η := by
  let μ := ν.toMeasure
  let readBits (k : ℕ) := table A k ∘ read (N := 2) A
  have hm (k : ℕ) : Measurable (readBits k) :=
    (measurable_table A k).comp (continuous_read _).measurable
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (SpinConfiguration 2)) :=
    ⟨fun k => MeasurableSpace.comap (readBits k) inferInstance,
      fun i j hij => by
        simp only [readBits, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (table_mono A hij),
      fun k => (hm k).comap_le⟩
  have hfull : MeasurableSpace.comap (read (N := 2) A) inferInstance ≤ ⨆ k, ℱ k := by
    have h := MeasurableSpace.comap_mono (g := read (N := 2) A) (table_full A)
    simpa only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, ℱ, readBits] using h
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure μ
  let G := F ∘ fillRegion A σ₀
  have hG : Measurable G := hF.comp (continuous_fill A σ₀).measurable
  have hcomp : F = G ∘ read A := by
    funext σ
    apply hdep
    intro x hx
    change x ∈ A at hx
    simp only [fillRegion, dite_eq_left hx]
    rfl
  have hfm : Measurable[MeasurableSpace.comap (read (N := 2) A) inferInstance] F := by
    rw [hcomp]
    exact hG.comp (Measurable.of_comap_le le_rfl)
  have hi : Integrable F μ := (memLp_top_of_bound hF.aestronglyMeasurable C
    (Eventually.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hb σ)).integrable (by simp)
  have hlim := hi.tendsto_eLpNorm_condExp (ℱ := ℱ) (hfm.stronglyMeasurable.mono hfull)
  filter_upwards [hlim.eventually_le_const (ENNReal.ofReal_pos.mpr hη)] with k hk
  let E := μ[F | ℱ k]
  have hE : StronglyMeasurable[MeasurableSpace.comap (readBits k) inferInstance] E :=
    stronglyMeasurable_condExp
  obtain ⟨g,_,hg⟩ := hE.exists_eq_measurable_comp
  let f (w : UniqueCFT.Entropy.Pattern (bits k A)) := max (-C) (min C (g w))
  have hlo : (fun _ : SpinConfiguration 2 => -C) ≤ᵐ[μ] E := by
    have h := condExp_mono (m := ℱ k) (integrable_const (-C)) hi
      (Eventually.of_forall (fun σ => (abs_le.mp (hb σ)).1))
    rwa [condExp_const (ℱ.le k)] at h
  have hhi : E ≤ᵐ[μ] (fun _ : SpinConfiguration 2 => C) := by
    have h := condExp_mono (m := ℱ k) hi (integrable_const C)
      (Eventually.of_forall (fun σ => (abs_le.mp (hb σ)).2))
    rwa [condExp_const (ℱ.le k)] at h
  have heq : E =ᵐ[μ] fun σ => f (readBits k σ) := by
    filter_upwards [hlo,hhi] with σ hl hu
    have hs : E σ = g (readBits k σ) := congrFun hg σ
    change E σ = max (-C) (min C (g (readBits k σ)))
    rw [← hs,min_eq_right hu,max_eq_right hl]
  refine ⟨f,fun w => abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hC) (min_le_left _ _)⟩,?_⟩
  change (∫ σ, |F σ - f (readBits k σ)| ∂μ) ≤ η
  have h_int : Integrable (E-F) μ := integrable_condExp.sub hi
  have hnorm :
      ENNReal.ofReal (∫ σ, |F σ - f (readBits k σ)| ∂μ) = eLpNorm (E-F) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h_int]
    apply congrArg ENNReal.ofReal
    apply integral_congr_ae
    filter_upwards [heq] with σ hσ
    rw [Pi.sub_apply,Real.norm_eq_abs,hσ,abs_sub_comm]
  exact ENNReal.ofReal_le_ofReal_iff hη.le |>.mp (hnorm.trans_le hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
