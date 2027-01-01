module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
import Mathlib.Tactic.Linarith

/-! Use one Euclidean envelope for each transformed branch. This
keeps the inequalities for different depths in a common unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {F : Frame κ}
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {v w : Family} {q : Sphere} {c d : Point 2} {r s : ℝ}

def Holds (F : Frame κ) (c : Point 2) (r : ℝ) (w : Family) : Prop :=
  ∀ i, radius ((w.2 i).center - c) + F.protect * (w.2 i).last F.ratio.val ≤ r

def Separate (F : Frame κ) (v w : Family) : Prop :=
  ∀ i j, Apart F.protect F.ratio.val (v.2 i) (w.2 j)

omit [Fintype κ]

theorem Holds.move (h : Holds F c r w) (hs : radius (c-d)+r ≤ s) :
    Holds F d s w := by
  intro i
  linarith only [h i,hs,Mobius.radius_sub_le (w.2 i).center c d]

theorem Holds.mono (h : Holds F c r w) (hs : r ≤ s) : Holds F c s w :=
  fun i => (h i).trans hs

theorem Holds.separate (hv : Holds F c r v) (hw : Holds F d s w) (he : r+s < radius (c-d)) :
    Separate F v w := by
  intro i j
  have hi := Mobius.radius_sub_le c (v.2 i).center d
  rw [radius_flip c (v.2 i).center] at hi
  unfold Apart
  linarith only [hi,he,hv i,hw j,Mobius.radius_sub_le (v.2 i).center (w.2 j).center d]

theorem Holds.join (hv : Holds F c r v) (hw : Holds F c r w) :
    Holds F c r (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using hv i
  | right i => simpa only [Flow.join,Fin.append_right] using hw i

theorem Separate.swap (h : Separate F v w) : Separate F w v := by
  intro i j
  rw [Apart,radius_flip,add_comm]
  exact h j i

theorem Separate.legal (h : Separate F v w) (hv : Legal F.protect F.ratio.val v.2)
    (hw : Legal F.protect F.ratio.val w.2) :
    Legal F.protect F.ratio.val (Flow.join v w).2 :=
  hv.join hw fun i j => .inl (h i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The product of disjoint packet states is exactly the legal
union state. Surrounding a whole packet by a chain applies its
packet operator, including the empty suffix. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] {F : Frame κ}
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    {v w : Family} {q : Sphere} {c d : Point 2} {r s : ℝ}

omit [Fintype κ] in
theorem Separate.insert (h : Separate F v w) (hf : Fit F) :
    Tree.Insertion F.protect F.ratio.val (Tree.nodes v) (Tree.nodes w) (fun _ => False) := by
  have hs (x) (hx : x ∈ Tree.nodes v) (y) (hy : y ∈ Tree.nodes w) :
      Apart F.protect F.ratio.val x y := by
    obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp hx
    obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp hy
    exact h i j
  refine ⟨Finset.disjoint_left.mpr ?_,fun x hx y hy =>
    Tree.exclusion hf.one F.ratio_ge (hs x hx y hy),?_⟩
  · intro x hx hy
    have hh := hs x hx x hy
    rw [Apart,sub_self] at hh
    have hz : radius (0 : Point 2) = 0 := by simp [QFTInfra.Foundation.radius]
    linarith only [hh,hz,mul_pos hf.pos (x.last_pos F.ratio_ge)]
  intro x hx y hy
  apply iff_false_intro
  apply Tree.exclusion hf.one F.ratio_ge
  rw [Apart,radius_flip,add_comm]
  exact hs x hx y hy

theorem combine (hf : Fit F) (hv : Legal F.protect F.ratio.val v.2)
    (hw : Legal F.protect F.ratio.val w.2) (h : Separate F v w) :
    b.state L D F (Flow.join v w) = b.state L D F v * b.state L D F w := by
  have hu := b.evaluates L D hf (h.legal hv hw)
  rw [Tree.nodes_join] at hu
  exact ((h.insert hf).graft hf.one F.ratio_ge hu (b.evaluates L D hf hw)).unique
    ((b.evaluates L D hf hv).clear (fun _ _ => id) _) hf.one F.ratio_ge

def Fits (F : Frame κ) (q : Sphere) (v : Family) :=
  ∀ i, radius ((v.2 i).center - q.1) + F.protect * (v.2 i).last F.ratio.val < q.2.val / F.protect

omit [Fintype κ] in
theorem Fits.legal (h : Fits F q v) (hv : Legal F.protect F.ratio.val v.2) (n : ℕ) :
    Legal F.protect F.ratio.val (Flow.join (ring q n) v).2 := by
  refine (legal_ring _ _ _ _).join hv ?_
  intro i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact Or.inr (Or.inr (h j))

theorem wrap (hf : Fit F) (hv : Legal F.protect F.ratio.val v.2)
    (h : Fits F q v) (n : ℕ) :
    b.state L D F (Flow.join (ring q n) v) =
      b.packet L D F.ratio q (b.state L D F v) n := by
  have hu := b.evaluates L D hf (h.legal hv n)
  rw [Tree.nodes_join] at hu
  have hi := b.evaluates L D hf hv
  cases n with
  | zero =>
    rw [Tree.nodes_ring_zero,empty_union] at hu
    exact hu.unique hi hf.one F.ratio_ge
  | succ n =>
    rw [Tree.nodes_ring_succ] at hu
    refine Tree.wrapped hf.one F.ratio_ge ?_ hi hu
    intro i he
    obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp he
    exact h j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
