module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A registered scalar table on the measured frame supplies a station
at every cell. The pressure calculations keep the same table across
the entire rod of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


open Network.Flow.Mark (Book)

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {A Δ : ℝ}

def scalarFee (l : Grade.Gain F o) (book : Book κ) (η : Wide)
    (C Δ D : ℝ) (M : Model F) :=
  Mixed.Pocket.itemCost F (Mixed.Magnetic.width F book) D (Mixed.Magnetic.base l η) (Mixed.Magnetic.bound F Δ)
    (Mixed.Magnetic.height C η) (Mixed.Magnetic.mark l η) (Mixed.Magnetic.slope F η)
    M.loss (Mixed.Pocket.stretchBy M (Mixed.Magnetic.width F book))

def sizeFee (F : Frame κ) (book : Book κ) (η : Wide) (C : ℝ) (M : Model F) :=
  |Mixed.Pocket.farCost (Mixed.Magnetic.width F book) (Mixed.Magnetic.height C η) (Mixed.Magnetic.slope F η)
    (Mixed.Pocket.face_tail M.radius)|

set_option maxHeartbeats 800000 in
theorem measured (l : Grade.Gain F o) (book : Book κ) (η : Wide) (C A Δ : ℝ)
    (hf : Fit F) (he : F.ends = book.ends) :
    ∃ D > (0:ℝ), ∀ M : Model F, 1 ≤ M.radius →
      scalarFee l book η C Δ D M ≤ M.cost → Mixed.Magnetic.mark l η ≤ M.mark →
      η.val*Mixed.Pocket.surface (Mixed.Magnetic.width F book) ≤ M.loss →
      ∀ (p : Grade.Sample l book η C A Δ) {ι : Type} (u : ι → Space) (x : ι)
        (h : Anchor (u x)),
      ∃ L : Station M u x (sizeFee F book η C M),
        L.read = Mixed.Magnetic.localAt p h.pole := by
  obtain ⟨D,hD,hd⟩ := Mixed.Magnetic.facet l book η C A Δ hf he
  refine ⟨D,hD,?_⟩
  intro M hR hC hm hs p ι u x h
  refine ⟨⟨Mixed.Magnetic.localAt p h.pole,?_,abs_nonneg _,?_⟩,rfl⟩
  · unfold Mixed.Magnetic.localAt Grade.Sample.L
    exact Mixed.Borel.actual (X := Graph) (z := fun _ => h.pole) (g := fun g => g)
      p.data.conformal book p.D F measurable_const measurable_id
  intro g r hg hr hu
  have hv : M.radius*r ≤ 1/8 := (le_mul_of_one_le_left (mul_pos M.radius_pos hr).le
    M.guard_pos).trans hu
  exact (hd M hC hm hs p hg hr (hv.trans (by norm_num)) h.norm h.unit h.length hR hv
    (cap hg) hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (M.price_pos _ _).le)

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
