module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the raw width from the requested loss and the first frame.
The price of an occurrence is selected after the raw width is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (inflation)
open Spherical.Mixed.Pocket (surface)
open Spherical.Mixed.Magnetic (width mark)
open Spherical.Projection.Registration (Model)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {η : ℝ}

def polarTolerance (F : Frame κ) (b : Book κ) (η : ℝ) :=
  (η/(4*32^3))/(1+surface (width F b))

private theorem surface_pos (F : Frame κ) (b : Book κ) : 0 < surface (width F b) := by
  have hk : 0 < width F b := F.period_pos.trans_le (le_max_left _ _)
  unfold surface inflation
  positivity

theorem polarTolerance_pos (F : Frame κ) (b : Book κ) (hη : 0 < η) :
    0 < polarTolerance F b η := by
  have hs := surface_pos F b
  unfold polarTolerance
  positivity

variable [Fintype κ]

theorem polar_terminal (l : Grade.Gain F o) (b : Book κ)
    (hf : Fit F) (he : F.ends = b.ends) (hη : 0 < η)
    (ξ : Wide) (hξ : ξ.val ≤ polarTolerance F b η) (C A Δ : ℝ) :
    ∃ M : Model F, M.guard = 16*(F.protect*F.period) ∧ M.radius*(1/8) = 1 ∧
      M.mark = mark l ξ ∧ M.loss + ξ.val ≤ η/4 ∧ 32^3*M.loss ≤ η/4 ∧
      ∃ T ≥ (0:ℝ), ∀ (p : Grade.Raw l b ξ C A Δ) (g : Graph),
        M.Valid g.point (1/8) Finset.univ g →
        |Mixed.Magnetic.Raw.globalAt p M g| ≤ T*M.price (1/8) g := by
  let ε := η/(4*32^3)
  let K := width F b
  have hs := surface_pos F b
  have h₁ : ξ.val * (1+surface K) ≤ ε := (le_div_iff₀ (add_pos zero_lt_one hs)).mp hξ
  have h₂ : ξ.val * surface K ≤ ε := by linarith only [h₁,ξ.nonneg]
  have h₃ : ξ.val ≤ ε := by linarith only [h₁,mul_nonneg ξ.nonneg (show 0 ≤ surface K from hs.le)]
  let ζ := max (2*ε) (max (ξ.val * inflation (16*K)+ε*distortion K*8^3) (2*ε*drag F K))
  have hr : Reserve F K ε ζ ξ :=
    ⟨by unfold ε; positivity,h₂,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M,hg,hR,hm,hl,_,T,hT,hp⟩ := terminal l b ξ C A Δ hf he hr
  refine ⟨M,hg,hR,hm,?_,?_,T,hT,hp⟩ <;> rw [hl] <;> unfold ε at * <;> linarith only [hη,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
