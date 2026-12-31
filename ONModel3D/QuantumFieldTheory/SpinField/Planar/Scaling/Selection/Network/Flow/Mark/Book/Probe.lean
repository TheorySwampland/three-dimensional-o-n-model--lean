module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Row
import Mathlib.Tactic.Linarith

/-! At a positive distance the two probes lie outside the unit opening. Signed covariance gives the three color conditions used by the leading expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

open Slot (Room Placement)
open QFTInfra.Foundation (radius)

variable {F : Frame κ} {u : ℝ} {k : ℕ}

theorem top_remote (h : Fit F) (p : Placement F u) (i : Fin F.ends.count) :
    Remote F (F.topWord i Frame.unit.2) := by
  refine ⟨(h.outer i).legal _,Slot.tuned_template F _ p.lattice,fun j => Or.inl ?_⟩
  simpa only [sub_zero] using! h.upper i Frame.unit.2 j

theorem axis (F : Frame κ) (k : ℕ) :
    radius (Pi.single 0 (F.ratio.val^k) : Point 2) = F.ratio.val^k := by
  have hp := pow_pos F.ratio.property k
  simp [radius,Pi.single_apply,Real.sqrt_sq hp.le]

theorem probe_remote (h : Fit F) (hk : 0 < k) (i : Fin 2) : Remote F (Room.far F k i) := by
  refine ⟨fun p q hpq => (hpq (Subsingleton.elim (α := Fin 1) p q)).elim,
    fun _ => Slot.tuned_of_power F (p := 0) (zpow_zero _).symm,fun _ => Or.inl ?_⟩
  change 1 + F.protect * 1 < radius (Pi.single 0 (F.ratio.val^k) : Point 2)
  rw [axis,mul_one]
  exact lt_of_lt_of_le (by nlinarith only [h.protect,h.ratio]) (le_self_pow₀ F.ratio_ge hk.ne')

variable {L} {x : Fin 2 → Space J} {d : J}

theorem colors (k : ℕ) (hL : Keeps L negative) (hm : Keeps L mirror) (hs : Keeps L swap)
    (hc : Carries x negative) (hr : Carries x mirror) (he : Carries x swap)
    (hi : ∀ i, x i ∈ inside J)
    (hn : ∀ i j, d * view L (Room.far F k i) (phi J j) = if i = j then 1 else 0) :
    Color L F.ratio (fun i => view L (Room.far F k i)) x d :=
  ⟨fun i => hc.polar hL i (hi i),
    fun i => Submodule.subset_span ⟨_,exterior_probe F k i,rfl⟩,hn,
    hr.off hm (Pi.single 0 (F.ratio.val^k),Frame.unit.2),
    he.equal hs (Pi.single 0 (F.ratio.val^k),Frame.unit.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
