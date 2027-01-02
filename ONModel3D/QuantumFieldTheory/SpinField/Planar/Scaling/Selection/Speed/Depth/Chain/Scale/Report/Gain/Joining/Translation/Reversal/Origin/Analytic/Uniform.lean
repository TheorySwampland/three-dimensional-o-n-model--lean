module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Source

/-! Collect the physical input for the exterior estimates. The affine curve and its velocity are fixed before the order, the templates and the observed support are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Shield.Spectator.Family (Across)
open Joint.Density (sheet scalar sheet_analytic sheet_base)
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    {γ v : ℝ → Fin d → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hv : AnalyticAt ℝ v 0)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

local notation "R₀" => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)

local notation "P₀" => (fun (w : Flow.Family) (q : Flow.Sphere) (i : Fin d) (z : ℝ) =>
  S.density.form (R₀ z) (w,q,i))



structure Uniform {V : Type} (t : Grade.Gain F o) (η : Wide) (x : (Fin d → ℝ) → Table.Map F.Tone)
    (S : F.Solvable ι T d o W) (γ v : V → ℝ → Fin d → ℝ) (G : Frame κ) (hf : Fit F) where
  K : ℝ
  B : ℝ
  C : ℝ
  H : ℝ
  A : ℝ
  R : ℝ
  hK : 1 ≤ K
  hB : 0 ≤ B
  hC : 1 ≤ C
  hH : 1 ≤ H
  hA : 0 ≤ A
  hR : 1 ≤ R
  source : ∀ i, InsertionBound F G η t.a K B (place t η (x := x) S (γ i) (v i))
  word : ∀ u (w : Flow.Family) (i : ℕ), Transfer.amount t.a w *
    |Arc.coeff 0 (fun y => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ u) y w) i| ≤ C^(1+i) * load G.ratio.val G.cost η.val w
  catalog : ∀ i, Catalog η (t.down ∘ x) (γ i) S hf (place t η (x := x) S (γ i) (v i)) R H A

include hx hb hr hc in
theorem uniform_of_catalog {V X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : V → X} (hd : ∀ i, ‖δ i‖ ≤ 1)
    {Γ : X → Fin d → ℝ} (hΓ : AnalyticAt ℝ Γ 0) (hz : Γ 0 = 0)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)
    (h : ∀ {K B : ℝ}, 1 ≤ K → 0 ≤ B →
      (∀ i, InsertionBound F G η t.a K B (place t η (x := x) S (along Γ δ i) (v i))) →
      ∃ R H A : ℝ, 1 ≤ R ∧ 1 ≤ H ∧ 0 ≤ A ∧
        ∀ i, Catalog η (t.down ∘ x) (along Γ δ i) S hf
          (place t η (x := x) S (along Γ δ i) (v i)) R H A) :
    Nonempty (Uniform t η x S (along Γ δ) v G hf) := by
  obtain ⟨C,hC,hW⟩ := ray_word t η hx hb hd hΓ hz hr hc
  obtain ⟨K,B,hK,hB,hP⟩ := ray_place t η hx hb hd hΓ hz hv hr hc hf S
  obtain ⟨R,H,A,hR,hH,hA,hT⟩ := h hK hB hP
  exact ⟨⟨K,B,C,H,A,R,hK,hB,hC,hH,hA,hR,hP,hW,hT⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
