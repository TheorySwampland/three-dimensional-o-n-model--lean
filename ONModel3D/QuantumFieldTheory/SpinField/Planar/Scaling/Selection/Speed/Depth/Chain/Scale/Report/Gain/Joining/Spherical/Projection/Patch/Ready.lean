module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Specialize the template bounds to the high frame. Both the
inner and outer words use the same reduced magnetic unit. -/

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
    {s : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


def Small (F : Frame κ) := ∀ i, ∀ j, radius ((F.ends.inner i).point j) ≤ 1/12

theorem small [Fintype κ] {b : Mark.Book κ} (he : F.ends = b.ends) (hb : b.hi ≤ 1/12) :
    Small F := by
  unfold Small
  rw [he]
  have hr (i : Ends.Slot b.left b.right) (j : Fin (Ends.inward b.left b.right i).size) :
      radius ((Ends.inward b.left b.right i).point j) ≤ 1/12 := by
    cases i with
    | inl i => exact (i.val.property j).2.le.trans hb
    | inr i => exact Fin.elim0 j
  exact fun i => hr ((Fintype.equivFin (Ends.Slot b.left b.right)).symm i)

structure Ready (M : Model F) (K : ℝ) (t : Spacing) : Prop where
  fit : Fit F
  small : Small F
  tiny : Tiny M t
  pos : 0 < K
  room : K ≤ 4*M.radius

structure UnitAt (F : Frame κ) (K s : ℝ) (ρ : Spacing) : Prop where
  scale : 0 < s
  eq : ρ.val = K*s
  lattice : ∃ j : ℤ, ρ.val = F.period^j
  short : ρ.val ≤ 1/4

namespace Ready

variable (h : Ready M K t) (r : UnitAt F K s ρ) {u : I → Space} {x : I}
    (p : Anchor (u x))

include r h in
theorem valid (i : Fin F.ends.count) :
    M.Valid u s {x} (image p ρ t (F.ends.inner i)) :=
  inner p h.tiny r.lattice r.short (h.small i) (h.fit.inner i)
    (r.eq.le.trans (mul_le_mul_of_nonneg_right h.room r.scale.le))

def sample (i : Fin F.ends.count) : M.Label u s {x} :=
  ⟨_,valid h r p i⟩

theorem price (i : Fin F.ends.count) :
    M.price s (sample h r p i).val ≤ cost M t K (F.ends.inner i) :=
  bound p h.pos r.scale r.eq r.short
    (fun j => (h.small i j).trans (by norm_num)) (valid h r p i)

include r h in
theorem outer (i : Fin F.ends.count) :
    M.Valid u (32*s) {x} (image p ρ t (F.ends.outer i)) := by
  refine registered p h.tiny r.lattice r.short
    (fun j => (h.fit.high i j).2.le) (h.fit.outer i) fun j => ?_
  have he := mul_le_mul_of_nonneg_left (h.fit.high i j).2.le ρ.property.le
  have hh := mul_le_mul_of_nonneg_right h.room r.scale.le
  linarith only [he,hh,r.eq,show 0 < ρ.val from ρ.property]

end Ready

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
