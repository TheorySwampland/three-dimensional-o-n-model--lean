module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Actual
import Mathlib.Tactic.Linarith

/-! Use the local chart of the given continuous kernel as the actual measurable station. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}

open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}

open Network.Flow.Mark (Book)

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {A Δ : ℝ}

set_option maxHeartbeats 800000 in
theorem measured (l : Grade.Gain F o) (book : Book κ) (η : Wide) (C A Δ : ℝ)
    (hf : Fit F) (he : F.ends = book.ends) :
    ∃ D > (0:ℝ), ∀ M : Model F, 1 ≤ M.radius →
      scalarFee l book η C Δ D M ≤ M.cost → Mixed.Magnetic.mark l η ≤ M.mark →
      η.val*Mixed.Pocket.surface (Mixed.Magnetic.width F book) ≤ M.loss →
      ∀ (p : Grade.Raw l book η C A Δ) {ι : Type} (u : ι → Space) (x : ι)
        (h : Anchor (u x)),
      ∃ L : Station M u x (sizeFee F book η C M),
        L.read = Mixed.Magnetic.Raw.localAt p h.pole := by
  obtain ⟨D,hD,hd⟩ := Mixed.Magnetic.Raw.facet l book η C A Δ hf he
  refine ⟨D,hD,?_⟩
  intro M hR hC hm hs p ι u x h
  refine ⟨⟨Mixed.Magnetic.Raw.localAt p h.pole,?_,abs_nonneg _,?_⟩,rfl⟩
  · unfold Mixed.Magnetic.Raw.localAt Grade.Raw.L
    exact Mixed.Borel.Raw.actual (X := Graph) (z := fun _ => h.pole) (g := fun g => g)
      p.exchangeable p.continuous book p.D F measurable_const measurable_id
  intro g r hg hr hu
  have hv : M.radius*r ≤ 1/8 := (le_mul_of_one_le_left (mul_pos M.radius_pos hr).le
    M.guard_pos).trans hu
  exact (hd M hC hm hs p hg hr (hv.trans (by norm_num)) h.norm h.unit h.length hR hv
    (cap hg) hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (M.price_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw
end
