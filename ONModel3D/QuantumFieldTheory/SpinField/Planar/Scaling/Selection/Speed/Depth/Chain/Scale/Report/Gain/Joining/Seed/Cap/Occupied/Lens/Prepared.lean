module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the common static readout bound. The reserve,
magnetic width, and lower threshold on the physical occurrence
price precede the choice of the pressure scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost)
open Spherical.Mixed.Magnetic (base bound height slope mark width)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Real (exp log)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    {U ζ : ℝ}

set_option maxHeartbeats 1800000 in
theorem prepared (l : Grade.Gain F o) (b : Book κ)
    (hf : Fit F) (he : F.ends = b.ends)
    (hu : F.protect ≤ U) (hF : Fit {F with protect := U})
    (hm : 2*(16*(F.protect*F.period)) ≤ U) (hζ : 0 < ζ) :
    ∃ e > (0:ℝ), ∀ η : Wide, η.val ≤ e → ∀ C A Δ : ℝ,
    ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ M : Model F,
      16*(U*F.period) ≤ M.guard → C₀ ≤ M.cost → mark l η ≤ M.mark →
      ∀ (p : Grade.Raw l b η C A Δ) {c : Point 2} {r R : ℝ} (v : View F c r),
        r ≤ R → ∀ {g u : Graph}, Away v M U R g → Away v M U R u →
        |linked p v g u| ≤ B * exp (ζ*log (R/r)) *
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
    (Mixed.Magnetic.height C η) (m.mark*exp m.loss) (slope F η) m.loss (stretch F K)
  let B := T*ticket F K m.loss^2
  refine ⟨max 1 X,le_max_left _ _,max 1 B,le_max_left _ _,?_⟩
  intro M hd hM hA p c r R v hR g u hx hy
  have h₂ : Reserve F K m.loss ζ η := hl.symm ▸ h η hη
  have h₃ : 2*m.guard ≤ U := by rw [hg]; exact hm
  exact (combine p v hf hu hd h₃ (hN p v.axis v.norm_axis) hζ h₂ hs ht (ht' p)
    ((le_max_right _ X).trans hM) (ha.le.trans hA) hR hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ B)
        (Real.exp_pos _).le) (mul_nonneg ((light M ζ hζ).price_pos _ _).le
          ((light M ζ hζ).price_pos _ _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
