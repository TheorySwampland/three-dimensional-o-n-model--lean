module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Inactive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.One

/-! One position of the ordinary grid. At inactive cells the score is
exactly zero. At active cells the error is the weighted distance to
the posterior of the marked crop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Chain.Detector (joint)
open Scaling
open scoped Classical


variable {N : Nets} {b : Bool} {w : Nets.Sample} {ν : Grid.Law}
    {n : ℕ} {h A L a B : ℝ} {u : Test} {R : Local.Region u} {x y : Point 2}

def sitePrice (N : Nets) (b : Bool) (w : Nets.Sample) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ) (n : ℕ)
    (x y : Point 2) (L c a B : ℝ) (j : Grid.Net.Index N.k L) : ℝ :=
  let r := N.anchor w (b,j.val)
  if hr : r ∈ R.roots (mesh n) ∧ Contains N.k (depth A h) L j.val then
    let T := markedTable N b w W ν z n h L c x y
    let H := Grid.heights N.k N.D
    let V := localTable ν W H N.k n h (depth A h) r (N.cellRecord b r (w,j.val))
    let m := Probe.meanProduct ν z (mesh n) h c x y
    Probe.rootPrice ν h a B (atRoot T j) V hr.2.labels u m (h * depth A h)
  else 0

theorem Ready.at_site (s : Ready R n A h) (hν : IsFreeBoundaryState betaChi ν)
    (z : Spacing → Spacing) (W : Grid.Window) (hℓ : N.length b = n*h)
    (f : Covers N b w R n (Mesh.depth A h) L)
    (c : ℝ) (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (ha : 0 < a) (hB : 1 ≤ B)
    (hb : Probe.Bounds ν h a B (markedTable N b w W ν z n h L c x y))
    (j : Grid.Net.Index N.k L) :
    let T := markedTable N b w W ν z n h L c x y
    let m := Probe.meanProduct ν z (mesh n) h c x y
    let F := tested ν (atRoot T j) u (h * Mesh.depth A h) m
    Integrable F (joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure ∧
      |(∫ p, F p ∂(joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure) -
        c ^ 2 * target N b w R ν z W A h n x y L j| ≤
      sitePrice N b w R ν z W A h n x y L c a B j := by
  intro T m F
  let r := N.anchor w (b,j.val)
  by_cases hr : r ∈ R.roots (mesh n)
  · have hj : j.val ∈ N.single w r b := (N.wide_frame w.1 b).mem_labels.mpr rfl
    have hi : Contains N.k (Mesh.depth A h) L j.val := f r hr j.val hj
    have ht := s.trim ν z W hℓ hr hj hi c hx hy
    have hp : h * Mesh.depth A h ≤ 100 * (h * Mesh.depth A h) :=
      le_mul_of_one_le_left (mul_nonneg s.spacing.le (zero_le_one.trans s.depth)) (by norm_num)
    let H := Grid.heights N.k N.D
    let t := N.cellRecord b r (w,j.val)
    have he := compare_one hν W H N.hk s.spacing s.length ha hB r t u
      hi.labels hi.avoids (ordinary_moment hν W N b w n h L) z c x y j hb (ht.mono hp)
    dsimp only [target, sitePrice]
    rw [ite_eq_left hr, dite_eq_left (And.intro hr hi)]
    exact he
  · have hz : F = fun _ => 0 := by
      funext p
      exact mul_eq_zero_of_left (s.inactive N b w ν z W c x y j hr p) _
    dsimp only [target, sitePrice]
    rw [ite_eq_right hr, dite_eq_right (fun h' => hr h'.1), hz]
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
