module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Position
import Mathlib.Tactic.Linarith

/-! Strict separation of the control squares validates every regular halo scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Set
open Contact (openSquare)

theorem Tile.Before.disjoint {dir : Bool} {P Q : Tile} (h : P.Before dir Q) :
    Disjoint (closure P.large) (closure Q.large) := by
  refine Set.disjoint_left.mpr fun w hp hq => ?_
  have hp' := (mem_closure_square (mul_pos two_pos P.pos)).mp hp
  have hq' := (mem_closure_square (mul_pos two_pos Q.pos)).mp hq
  cases dir with
  | false =>
    change P.z.re + 2*P.d < Q.z.re - 2*Q.d at h
    linarith only [h,(abs_le.mp hp'.1).2,(abs_le.mp hq'.1).1]
  | true =>
    change Q.z.im + 2*Q.d < P.z.im - 2*P.d at h
    linarith only [h,(abs_le.mp hp'.2).1,(abs_le.mp hq'.2).2]

theorem Tile.valid {ι : Type*} (P : ι → Tile) {μ : FieldLaw 2} {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hs : Halo.Smooth (fun i => (P i).halo) μ t)
    (hp : ∀ ⦃i j⦄, i ≠ j → ∃ dir, (P i).Before dir (P j) ∨ (P j).Before dir (P i)) :
    Halo.Valid (fun i => (P i).halo) μ t := by
  refine ⟨ht,hs,?_,?_⟩
  · intro i
    refine ⟨(P i).z, ((P i).bounds ht).1 (subset_closure ?_)⟩
    simp [Tile.small, openSquare, (P i).pos]
  · intro i j hij
    obtain ⟨dir,hd⟩ := hp hij
    have hsep : Disjoint (closure (P i).large) (closure (P j).large) :=
      hd.elim Tile.Before.disjoint (fun h => h.disjoint.symm)
    exact hsep.mono (((P i).bounds ht).2.2.trans subset_closure)
      (((P j).bounds ht).2.2.trans subset_closure)

theorem big_valid (r : ℝ) (hr : 0 < r) {μ : FieldLaw 2} {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hs : Halo.Smooth (fun i => (big r hr i).halo) μ t) :
    Halo.Valid (fun i => (big r hr i).halo) μ t :=
  Tile.valid (big r hr) ht hs (fun _ _ hij => big_pairwise r hr hij)

theorem cut_valid (r : ℝ) (hr : 0 < r) {P Q : Tile}
    (hP : closure P.large ⊆ openSquare 0 (2*r))
    (hQ : closure Q.large ⊆ openSquare 0 (2*r)) {high : Bool} (hPQ : P.Before high Q)
    {μ : FieldLaw 2} {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hs : Halo.Smooth (fun i => (cut r hr P Q i).halo) μ t) :
    Halo.Valid (fun i => (cut r hr P Q i).halo) μ t :=
  Tile.valid (cut r hr P Q) ht hs (fun _ _ hij => cut_pairwise r hr hP hQ hPQ hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
