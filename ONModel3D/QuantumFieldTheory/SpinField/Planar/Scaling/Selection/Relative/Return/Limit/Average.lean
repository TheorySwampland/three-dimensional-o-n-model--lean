module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Row
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Average a limiting row over the realized field. Conditional
expectation contracts its full variation distance from a field row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter MeasureTheory
open Selection.Letter.Packet.Field.Plane
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predicted_simplex)
open scoped ENNReal InnerProductSpace

section Projection

variable {Ξ ι : Type*} {D : MeasurableSpace Ξ} [Fintype ι]
    [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ}

private theorem projection_variation [IsProbabilityMeasure ρ]
    (hD : D ≤ mΞ) (x : SquareRow ρ ι) :
    variation (fun i => Projection.operator ρ hD (x i)) ≤ variation x := by
  let P := Projection.operator ρ hD
  have hp {x : Lp ℝ 2 ρ} (hx : 0 ≤ x) : 0 ≤ P x := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Projection.represents hD x,condExp_nonneg (m := D)
      ((Lp.coeFn_nonneg x).mpr hx)] with ω h₁ h₂
    exact h₁ ▸ h₂
  have hmono : Monotone P := fun a b hab => sub_nonneg.mp (by
    rw [← map_sub]
    exact hp (sub_nonneg.mpr hab))
  have habs (a : Lp ℝ 2 ρ) : |P a| ≤ P |a| := by
    exact abs_le'.mpr ⟨hmono (le_abs_self a),by simpa only [map_neg] using hmono (neg_le_abs a)⟩
  let a := ∑ i, |P (x i)|
  have hsum : a ≤ P (∑ i, |x i|) := by
    rw [map_sum]
    exact Finset.sum_le_sum fun i _ => habs (x i)
  have hpos : 0 ≤ a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm := HasSolidNorm.solid (show |a| ≤ |P (∑ i, |x i|)| by
    rwa [abs_of_nonneg hpos,abs_of_nonneg (hpos.trans hsum)])
  exact hnorm.trans (Projection.bound hD _)

end Projection

variable {Ω Ξ ι : Type*} [Fintype ι] [m : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure μ] in
theorem average_row {G : Ξ → Ω} (hG : MeasurePreserving G ρ μ)
    (a : SquareRow μ ι) (b : SquareRow ρ ι)
    (hb : ∀ᵐ ξ ∂ρ, ProbabilityRow (fun i => b i ξ))
    {R : ℝ} (hR : variation (fun i => Lp.compMeasurePreservingₗᵢ ℝ G hG (a i)-b i) ≤ R) :
    ∃ f : SquareRow μ ι, (∀ᵐ ω ∂μ, ProbabilityRow (fun i => f i ω)) ∧
      variation (a-f) ≤ R ∧ ∀ i (X : Lp ℝ 2 μ),
        ⟪f i,X⟫_ℝ = ⟪b i,Lp.compMeasurePreservingₗᵢ ℝ G hG X⟫_ℝ := by
  let D := m.comap G
  let _ : MeasurableSpace Ξ := mΞ
  have hD : D ≤ mΞ := hG.measurable.comap_le
  let P := Projection.operator ρ hD
  let J := Lp.compMeasurePreservingₗᵢ ℝ G hG (p := 2) (E := ℝ)
  have hm (i : ι) : StronglyMeasurable[D] (ρ[⇑(b i) | D]) := stronglyMeasurable_condExp
  choose f hf he using fun i => (hm i).exists_eq_measurable_comp
  have hF (i : ι) : MemLp (f i) 2 μ := by
    rw [← hG.map_eq]
    apply (memLp_map_measure_iff (hf i).aestronglyMeasurable hG.aemeasurable).2
    rw [← he i]
    exact (Lp.memLp (b i)).condExp one_le_two
  let F (i : ι) := (hF i).toLp (f i)
  have hcomp (i : ι) : J (F i) = P (b i) := by
    have heq : (ρ[⇑(b i) | D]) =ᵐ[ρ] f i ∘ G := ae_of_all _ (fun ξ => congrFun (he i) ξ)
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hG).trans
      ((hG.quasiMeasurePreserving.ae_eq_comp (hF i).coeFn_toLp).trans
        (heq.symm.trans (Projection.represents hD _).symm))
  have hmeas (X : Lp ℝ 2 μ) : AEStronglyMeasurable[D] (J X) ρ := by
    have hG' : @Measurable Ξ Ω D m G := fun s hs => ⟨s,hs,rfl⟩
    exact ((Lp.stronglyMeasurable X).comp_measurable hG').aestronglyMeasurable.congr
      (Lp.coeFn_compMeasurePreserving _ hG).symm
  have hfix (X : Lp ℝ 2 μ) : P (J X) = J X :=
    Lp.ext ((Projection.represents hD (J X)).trans
      (condExp_of_aestronglyMeasurable' hD (hmeas X) ((Lp.memLp (J X)).integrable one_le_two)))
  have habs (X : Lp ℝ 2 μ) : J |X| = |J X| := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving |X| hG,Lp.coeFn_compMeasurePreserving X hG,
      Lp.coeFn_abs (J X),hG.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_abs X)] with ξ h₁ h₂ h₃ h₄
    change J (|X|) ξ = (|X|) (G ξ) at h₁
    change J X ξ = X (G ξ) at h₂
    simp only [Function.comp_apply] at h₄
    rw [h₁,h₃,h₂,h₄]
  have hrow : ∀ᵐ ω ∂μ, ProbabilityRow (fun i => f i ω) := by
    have hP : MeasurableSet {ω | ProbabilityRow (fun i => f i ω)} := by
      have hp : MeasurableSet (⋂ i : ι, {ω | 0 ≤ f i ω}) :=
        MeasurableSet.iInter fun i => measurableSet_le measurable_const (hf i).measurable
      have hq : MeasurableSet {ω | ∑ i, f i ω = 1} :=
        measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ => (hf i).measurable) measurable_const
      simpa only [ProbabilityRow,Set.ofPred_and,Set.ofPred_forall] using hp.inter hq
    rw [← hG.map_eq,ae_map_iff hG.aemeasurable hP]
    filter_upwards [predicted_simplex hD hb (fun i => Lp.aestronglyMeasurable (b i)),
      ae_all_iff.mpr fun i => ae_of_all _ (fun ξ => congrFun (he i) ξ)] with ξ hx heq
    change ProbabilityRow (fun i => ρ[⇑(b i) | D] ξ) at hx
    simp_rw [Function.comp_apply] at heq
    simpa only [heq] using hx
  have hprob : ∀ᵐ ω ∂μ, ProbabilityRow (fun i => F i ω) := by
    filter_upwards [hrow,ae_all_iff.mpr fun i => (hF i).coeFn_toLp] with ω hw heq
    change ∀ i, F i ω = f i ω at heq
    rwa [show (fun i => F i ω) = (fun i => f i ω) from funext heq]
  refine ⟨F,hprob,?_,fun i X => ?_⟩
  · have hvar : variation (fun i => J (a i-F i)) = variation (a-F) := by
      simp only [variation,← habs,← map_sum,J.norm_map,Pi.sub_apply]
    have hsplit (i : ι) : J (a i-F i) = P (J (a i)-b i) := by
      rw [map_sub,map_sub,hcomp,hfix]
    rw [← hvar,funext hsplit]
    exact (projection_variation hD _).trans hR
  · rw [← J.inner_map_map,hcomp]
    exact Projection.inner hD _ (hmeas X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
