module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Retained

/-! Reindexing and summing the marked posterior comparisons over all
ordinary sites. The centering constant is common across the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Chain.Detector (joint)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {ν : Grid.Law}
    {n : ℕ} {h A L a B : ℝ} {u : Test} {R : Local.Region u} {x y : Point 2}

theorem retained_sum {I : Type} [Fintype I] (ν : Grid.Law)
    (T : Grid.Table (I ⊕ Fin 2)) (u : Test) (M m : ℝ) (p : Probe.Sample (I ⊕ Fin 2)) :
    Probe.retained ν T u M m p = ∑ j : I, tested ν (atRoot T j) u M m p := by
  rw [Probe.retained, Probe.kept, Finset.sum_mul]
  rfl

theorem Ready.retained (s : Ready R n A h) (hν : IsFreeBoundaryState betaChi ν)
    (z : Spacing → Spacing) (W : Grid.Window) (hℓ : N.length b = n*h)
    (f : Covers N b w R n (Mesh.depth A h) L)
    (c : ℝ) (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (ha : 0 < a) (hB : 1 ≤ B)
    (hb : Probe.Bounds ν h a B (markedTable N b w W ν z n h L c x y)) :
    let T := markedTable N b w W ν z n h L c x y
    let m := Probe.meanProduct ν z (mesh n) h c x y
    let F := Probe.retained ν T u (h * Mesh.depth A h) m
    |(∫ p, F p ∂(joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure) -
      c ^ 2 * recorded N b R ν z W A h n x y w| ≤
      ∑ j, sitePrice N b w R ν z W A h n x y L c a B j := by
  intro T m F
  have hs (j) := s.at_site hν z W hℓ f c hx hy ha hB hb j
  unfold F
  simp_rw [retained_sum]
  rw [integral_finsetSum _ fun j _ => (hs j).1, f.target ν z W x y, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hs j).2)

def designPrice (N : Nets) (b : Bool) (w : Nets.Sample) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ) (n : ℕ)
    (x y : Point 2) (L c a B : ℝ)
    (j : Probe.Selection (Grid.Net.Index N.k L ⊕ Fin 2)) : ℝ :=
  let T := markedTable N b w W ν z n h L c x y
  let m := Probe.meanProduct ν z (mesh n) h c x y
  Probe.longPrice ν h a B T u m (h * depth A h) j +
    ∑ t, sitePrice N b w R ν z W A h n x y L c a B t

theorem Ready.design (s : Ready R n A h) (hν : IsFreeBoundaryState betaChi ν)
    (z : Spacing → Spacing) (W : Grid.Window) (hℓ : N.length b = n*h)
    (f : Covers N b w R n (Mesh.depth A h) L)
    (c : ℝ) (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (ha : 0 < a) (hB : 1 ≤ B)
    (hb : Probe.Bounds ν h a B (markedTable N b w W ν z n h L c x y))
    (j : Probe.Selection (Grid.Net.Index N.k L ⊕ Fin 2)) {E : ℝ}
    (hr : Chain.MeanAbs (joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure
      (Probe.rigidTest ν (markedTable N b w W ν z n h L c x y) u
        (Probe.meanProduct ν z (mesh n) h c x y)) E) :
    |c ^ 2 * Probe.variation ν z (mesh n) u h x y -
      c ^ 2 * recorded N b R ν z W A h n x y w| ≤
    designPrice N b w R ν z W A h n x y L c a B j + E := by
  let T := markedTable N b w W ν z n h L c x y
  let m := Probe.meanProduct ν z (mesh n) h c x y
  let F := Probe.retained ν T u (h * Mesh.depth A h) m
  have hp := (Probe.retained_bound (ordinary_moment hν W N b w n h L)
    z (mesh n) c m R.margin s.width s.buffer hx hy hb s.spacing ha hB j hr).2
  have hq := s.retained hν z W hℓ f c hx hy ha hB hb
  exact ((abs_sub_le _ (∫ p, F p ∂(joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure) _).trans
    (add_le_add hp hq)).trans_eq (add_right_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
