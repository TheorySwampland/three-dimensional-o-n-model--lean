module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Facet

/-! Obtain the local face estimate on the uncompleted scalar kernel, with the same per-occurrence price and support hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical
open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Raw t b η C A Δ

open Projection.Registration (Model)
variable {m : Model F} {g : Graph} {s : ℝ}
local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height C η
local notation "D₀" => slope F η
local notation "M₀" => itemCost F (K₀) M (C₀) (H₀) (P₀) (A₀) (D₀) m.loss (stretchBy m (K₀))

variable {ι : Type} {x : ι → Atlas.Space} {I : Finset ι}


theorem facet (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends) :
    ∃ M > (0:ℝ), ∀ m : Model F,
      itemCost F (width F b) M (base t η) (bound F Δ) (height C η) (mark t η) (slope F η) m.loss (stretchBy m (width F b)) ≤ m.cost →
      (mark t η) ≤ m.mark → η.val * surface (width F b) ≤ m.loss →
      ∀ (p : Grade.Raw t b η C A Δ) {ι : Type} {x : ι → Atlas.Space} {I : Finset ι} {s : ℝ} {g : Graph},
      m.Valid x s I g → 0 < s → m.radius*s ≤ 1 →
      ∀ {z w : Atlas.Space} {J : ℝ}, ‖z‖ = 1 → ‖w‖ = 1 → 1 ≤ dist w (-z) →
        1 ≤ J → J*s ≤ 1/8 → g.Cap B (J*s) w → m.guard*(J*s) ≤ 1/8 →
        |localAt p z g| ≤ farCost (width F b) (height C η) (slope F η) (face_tail J) * m.price s g := by
  obtain ⟨M,hM,h⟩ := uniform t b η C A Δ hf he
  refine ⟨M,hM,?_⟩
  intro m hc ha hl p ι x I s g hg hs hm z w J hz hw hd hJ ht hcap hu
  have h₀ := h p z hz
  have h₁ := paid (m := m) (positive p h₀) hc ha hl g s
  rw [localAt,← Real.norm_eq_abs]
  exact (face_price hg hs hm hcap hu hJ ht hw hd m.loss_pos h₀).trans
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₀.pos (Real.exp_pos _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
