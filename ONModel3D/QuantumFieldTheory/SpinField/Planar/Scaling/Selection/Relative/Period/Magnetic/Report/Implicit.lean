module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Contract
public import Mathlib.Analysis.Analytic.Constructions
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Implicit
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The analytic fixed point chart is obtained by a block inverse
at the stationary table. Its value there equals the limit of the
physical iteration on the closed set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → E → E} {o : X} {y : E}

private def system (G : X → E → E) (p : X × E) := (p.1,p.2 - G p.1 p.2)

private theorem block_bijective [CompleteSpace E] (T : X × E →L[ℝ] E)
    (hu : IsUnit (1 - T.comp (ContinuousLinearMap.inr ℝ X E))) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ X E).prod
      (ContinuousLinearMap.snd ℝ X E - T)) := by
  let J := (ContinuousLinearMap.fst ℝ X E).prod (ContinuousLinearMap.snd ℝ X E - T)
  let K := 1 - T.comp (ContinuousLinearMap.inr ℝ X E)
  have hK : Function.Bijective K := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a,x⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    have hx : K x = 0 := congrArg Prod.snd h
    rw [(injective_iff_map_eq_zero K).mp hK.1 _ hx]
    rfl
  intro p
  obtain ⟨x,hx⟩ := hK.2 (p.2 - (J (p.1,0)).2)
  refine ⟨(p.1,0) + (0,x),?_⟩
  rw [map_add]
  refine Prod.ext (show p.1 + 0 = p.1 from add_zero _) ?_
  change (J (p.1,0)).2 + K x = p.2
  rw [hx,add_sub_cancel]

variable [CompleteSpace E] [CompleteSpace X]

private theorem regular (hg : AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,y))
    (h : Contract (G o) s L ε) (hy : y ∈ s) (hf : G o y = y) :
    ∃ J : (X × E) ≃L[ℝ] (X × E), fderiv ℝ (system G) (o,y) = J.toContinuousLinearMap := by
  let T := fderiv ℝ (fun p : X × E => G p.1 p.2) (o,y)
  have hd : HasFDerivAt (fun p : X × E => G p.1 p.2) T (o,y) :=
    hg.differentiableAt.hasFDerivAt
  have hv : HasFDerivAt (G o) (T.comp (ContinuousLinearMap.inr ℝ X E)) y :=
    hd.comp y (hasFDerivAt_prodMk_right o y)
  let J := (ContinuousLinearMap.fst ℝ X E).prod (ContinuousLinearMap.snd ℝ X E - T)
  have hj : Function.Bijective J := block_bijective T (h.unit hy hf hv)
  refine ⟨ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hj.1)
    (LinearMap.range_eq_top.mpr hj.2),?_⟩
  have hs : HasFDerivAt (system G) J (o,y) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hd)
  exact hs.fderiv.trans (ContinuousLinearEquiv.coe_ofBijective J _ _).symm

theorem Contract.chart (h : Contract (G o) s L ε) (hy : y ∈ s) (hf : G o y = y)
    (hg : AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,y)) :
    ∃ U : X → E, AnalyticAt ℝ U o ∧ U o = y ∧
      (∀ᶠ x in 𝓝 o, G x (U x) = U x) ∧
      ∀ᶠ p : X × E in 𝓝 (o,y), G p.1 p.2 = p.2 → p.2 = U p.1 := by
  have ha : AnalyticAt ℝ (system G) (o,y) := analyticAt_fst.prod (analyticAt_snd.sub hg)
  obtain ⟨J,hJ⟩ := regular hg h hy hf
  obtain ⟨V,hV,h₀,h₁,h₂⟩ := Selection.Path.Move.inverse_field ha hJ
  have he : system G (o,y) = (o,0) := Prod.ext rfl (sub_eq_zero.mpr hf.symm)
  rw [he] at hV h₀ h₂
  have hi : AnalyticAt ℝ (fun x : X => (x,(0:E))) o := analyticAt_id.prod analyticAt_const
  refine ⟨fun x => (V (x,0)).2,analyticAt_snd.comp (hV.comp_of_eq hi rfl),congrArg Prod.snd h₀,?_,?_⟩
  · filter_upwards [hi.continuousAt.eventually h₂] with x hx
    change system G (V (x,0)) = (x,0) at hx
    have h₃ : (V (x,0)).1 = x := congrArg Prod.fst hx
    have h₄ : (V (x,0)).2 - G (V (x,0)).1 (V (x,0)).2 = 0 := congrArg Prod.snd hx
    rw [h₃] at h₄
    exact (sub_eq_zero.mp h₄).symm
  filter_upwards [h₁] with p hp hz
  have hw : system G p = (p.1,0) := Prod.ext rfl (sub_eq_zero.mpr hz.symm)
  change V (system G p) = p at hp
  rw [hw] at hp
  exact congrArg Prod.snd hp.symm

theorem Contract.branch (h : Contract (G o) s L ε) (hy : y ∈ s)
    (hg : ∀ z, AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,z)) :
    ∃ U : X → E, AnalyticAt ℝ U o ∧ U o ∈ s ∧
      (∀ᶠ x in 𝓝 o, G x (U x) = U x) ∧ Tendsto (fun n => (G o)^[n] y) atTop (𝓝 (U o)) ∧
      ∀ᶠ p : X × E in 𝓝 (o,U o), G p.1 p.2 = p.2 → p.2 = U p.1 := by
  have hc (z : E) : ContinuousAt (G o) z := (hg z).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨z,hz,hf,ht⟩ := h.limit hy fun x _ => hc x
  obtain ⟨U,hU,he,hu,hw⟩ := h.chart hz hf (hg z)
  exact ⟨U,hU,he.symm ▸ hz,hu,by rwa [he],by rwa [he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
