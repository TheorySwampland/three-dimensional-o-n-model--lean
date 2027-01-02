module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Terminal
import Mathlib.Tactic.Positivity

/-! Fix the uniform static constants for arbitrary pairs of exteriors and an arbitrary registered middle graph. The middle scale and the pressure scale may be chosen afterward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost)
open Spherical.Mixed.Magnetic (base bound height slope mark width)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (Away View reserve Reserve light terminal ticket stretch)
open Real (exp log)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    {U ζ : ℝ}

set_option maxHeartbeats 2200000 in
theorem prepared (l : Grade.Gain F o) (b : Book κ)
    (hf : Fit F) (he : F.ends = b.ends)
    (hu : F.protect ≤ U) (hF : Fit {F with protect := U})
    (hm : 2*(16*(F.protect*F.period)) ≤ U) (hζ : 0 < ζ) :
    ∃ e > (0:ℝ), ∀ η : Wide, η.val ≤ e → ∀ C A Δ : ℝ,
    ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ M : Model F,
      16*(U*F.period) ≤ M.guard → C₀ ≤ M.cost → mark l η ≤ M.mark →
      ∀ (p : Grade.Raw l b η C A Δ) {c : Point 2} {r R s : ℝ} (v : View F c r),
        r ≤ R → 0 < s → s ≤ 1/8 → ∀ {J g u : Graph}, Folded.Full M J →
        Away v M U R g → Away v M U R u → Loose v M.guard U true J g →
        Loose v M.guard U false J u →
        |joined p v J (axis M J) g u| ≤ B * exp (ζ*log (R/r)) *
          (excess F ζ s * (light M ζ hζ).price s J) *
          ((light M ζ hζ).price R g * (light M ζ hζ).price R u) := by
  let K := width F b
  have hK : 0 < K := F.period_pos.trans_le (le_max_left _ _)
  obtain ⟨ε,_,e,he',h⟩ := reserve F hK hζ
  refine ⟨e,he',?_⟩
  intro η hη C A Δ
  obtain ⟨m,hg,hs,ha,hl,hb,T,ht,ht'⟩ := terminal l b η C A Δ hf he (h η hη)
  have h₁ : mark l η ≤ m.mark*exp m.loss := ha.ge.trans
    (le_mul_of_one_le_right m.mark_pos.le (Real.one_le_exp m.loss_pos.le))
  obtain ⟨N,_,hN⟩ := Mixed.Magnetic.Raw.uniform_strong l b η C A Δ hf he hu hF hb h₁
  let X := itemCost {F with protect := U} K N (m.cost*exp m.loss) (bound F Δ)
    (height C η) (m.mark*exp m.loss) (slope F η) m.loss (stretch F K)
  let B := T*ticket F K m.loss^2
  refine ⟨max 1 (max m.cost X),le_max_left _ _,max 1 B,le_max_left _ _,?_⟩
  intro M hd hM hA p c r R s v hR hs₀ hs₁ J g u hj hx hy hx' hy'
  have h₂ : Lens.Reserve F K m.loss ζ η := hl.symm ▸ h η hη
  have h₃ : 2*m.guard ≤ U := by rw [hg]; exact hm
  have hc := (le_max_right (1:ℝ) (max m.cost X)).trans hM
  refine (combine p v hf hu hd h₃ (hN p v.axis v.norm_axis) hζ h₂ hs ht (ht' p)
    ((le_max_right _ X).trans hc) (ha.le.trans hA) ((le_max_left _ _).trans hc)
      hR hs₀ hs₁ hx hy hj hx' hy').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ B) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le ((light M ζ hζ).price_pos _ _).le))
        (mul_nonneg ((light M ζ hζ).price_pos _ _).le ((light M ζ hζ).price_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
