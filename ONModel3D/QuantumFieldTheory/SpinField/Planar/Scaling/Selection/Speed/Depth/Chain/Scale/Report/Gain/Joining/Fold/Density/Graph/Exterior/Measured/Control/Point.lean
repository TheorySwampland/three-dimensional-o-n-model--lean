module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose an actual allowed atom as the lattice origin of a normalized diagram. After undoing the exact dilation its displacement is controlled by one of the original items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

open Magnetic.Word.Geometry (Allowed scene loc)
open QFTInfra.Foundation (Point radius)

variable {v : Flow.Family} {t t₀ : F.Tone} {z c : Point 2} {a : ℤ}


theorem exists_atom (t : F.Tone) : ∃ u : Cut.Atom (Contact.form t), Allowed u := by
  let i : Fin t.val.val.1 := ⟨0,Nat.pos_of_ne_zero (Flow.label_nonempty t.val)⟩
  let P := Flow.kinds t.val.val
  by_cases hp : P i = 0
  · have hi : i ∈ Flow.single P := mem_filter.mpr ⟨mem_univ i,hp⟩
    exact ⟨.inl ⟨0,card_pos.mpr ⟨i,hi⟩⟩,trivial⟩
  have hi : i ∈ Flow.chained P := mem_filter.mpr ⟨mem_univ i,hp⟩
  refine ⟨.inr (⟨0,card_pos.mpr ⟨i,hi⟩⟩,0,0,0),Nat.zero_lt_succ _,?_⟩
  simp [radius]

theorem location (t : F.Tone) :
    ∃ i, radius (Limb.origin t - (t.val.val.2 i).center) ≤
      4*(t.val.val.2 i).last F.ratio.val := by
  have h := exists_atom t
  obtain ⟨i,_,hu,hd⟩ := Magnetic.Word.Geometry.item t h.choose h.choose_spec
  refine ⟨i,?_⟩
  rw [Limb.origin,Signal.shift,dite_eq_left h]
  exact hd.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem restored (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (he : Enclosed F R c v) :
    radius (F.period^Flow.period F.ratio.val F.period v • Limb.origin t - c) ≤
      5*exp R := by
  let d := Measure.unit F v
  have hh : Enclosed F R c (Flow.Slot.shrinkBy d t.val.val) := by
    unfold d
    rw [ht,Measure.restore]
    exact he
  obtain ⟨i,hi⟩ := location t
  obtain ⟨hd,_,hu⟩ := hh i
  change radius (c - ((t.val.val.2 i).scale d).center) ≤ _ at hd
  change ((t.val.val.2 i).scale d).last _ ≤ _ at hu
  rw [Flow.Item.center_scale,Flow.radius_flip] at hd
  rw [Flow.Item.last_scale] at hu
  refine (Room.triangle (d.val • Limb.origin t) (d.val • (t.val.val.2 i).center) c).trans ?_
  rw [← smul_sub,Stress.Geometry.radius_smul d.property.le]
  linarith only [mul_le_mul_of_nonneg_left hi d.property.le,hd,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
