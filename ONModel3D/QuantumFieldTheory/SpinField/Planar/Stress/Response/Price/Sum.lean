module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Price

/-! Summing the price on the actual table. A common bound on endpoint
dependence suffices for both long tuples and the replacement of local
posteriors. It may depend on the public design. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Nets)
open scoped Classical


variable {N : Nets} {b : Bool} {w : Nets.Sample} {ν : Grid.Law}
    {n : ℕ} {h A L a B c d D C E : ℝ} {u : Test} {R : Local.Region u}
    {W : Grid.Window} {z : Spacing → Spacing} {x y : Point 2}

def Endpoints (N : Nets) (b : Bool) (w : Nets.Sample) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ) (n : ℕ)
    (x y : Point 2) (L c E : ℝ) : Prop :=
  let T := Root.markedTable N b w W ν z n h L c x y
  let M := depth A h
  Protected T ν (mesh n) u h (h*M) E ∧
    ∀ j : Grid.Net.Index N.k L,
      let r := N.anchor w (b,j.val)
      r ∈ R.roots (mesh n) →
      let V := Root.localTable ν W (Grid.heights N.k N.D) N.k n h M r
        (N.cellRecord b r (w,j.val))
      localTV T V ν (mesh n) h (h*M) ≤ E

theorem Uniform.reroot {I : Type} [Fintype I] {T : Grid.Table (I ⊕ Fin 2)}
    {K : ℝ} (ht : Uniform T u h a B c D d K) (j : I) :
    Uniform (Root.atRoot T j) u h a B c D d K :=
  ⟨ht.spacing, ht.small, ht.rate, ht.envelope, ht.center, ht.dimension, ht.radius, ht.positions,
    ht.positive, ht.motion⟩

theorem Uniform.sum_nonneg {I : Type} [Fintype I] {T : Grid.Table (I ⊕ Fin 2)}
    (ht : Uniform T u h a B c D d C) (E : ℝ) :
    0 ≤ sumPrice h a B D d C E := by
  have he := ht.nonneg E
  have hd := (Grid.dimension_pos _).trans_le ht.dimension
  unfold sumPrice
  positivity

theorem Endpoints.site (hp : Endpoints N b w R ν z W A h n x y L c E)
    (s : Root.Ready R n A h) (hℓ : N.length b = n*h)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (hm : 8 ≤ depth A h)
    (hb : Probe.Bounds ν h a B (Root.markedTable N b w W ν z n h L c x y))
    (hs : Support.Inside (Root.markedTable N b w W ν z n h L c x y) (mesh n) h)
    (ht : Uniform (Root.markedTable N b w W ν z n h L c x y) u h a B
      (Probe.meanProduct ν z (mesh n) h c x y) D d C)
    (j : Grid.Net.Index N.k L) :
    Root.sitePrice N b w R ν z W A h n x y L c a B j ≤ sumPrice h a B D d C E := by
  let r := N.anchor w (b,j.val)
  dsimp only [Root.sitePrice]
  split
  next hr =>
    have hj : j.val ∈ N.single w r b := (N.wide_frame w.1 b).mem_labels.mpr rfl
    have he := s.trim ν z W hℓ hr.1 hj hr.2 c hx hy
    have hd : 8*h ≤ h * depth A h := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hm s.spacing.le
    exact (ht.reroot j).root (hb.reroot (.inl j)) (hs.reroot (.inl j)) he
      (mul_pos s.spacing (zero_lt_one.trans_le s.depth)) hd (hp.2 j hr.1)
  next => exact ht.sum_nonneg _

theorem Endpoints.total (hp : Endpoints N b w R ν z W A h n x y L c E)
    (s : Root.Ready R n A h) (hℓ : N.length b = n*h)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (hm : 524288 ≤ depth A h)
    (hb : Probe.Bounds ν h a B (Root.markedTable N b w W ν z n h L c x y))
    (ht : Uniform (Root.markedTable N b w W ν z n h L c x y) u h a B
      (Probe.meanProduct ν z (mesh n) h c x y) D d C) :
    ∃ j : Probe.Selection (Grid.Net.Index N.k L ⊕ Fin 2),
      Root.designPrice N b w R ν z W A h n x y L c a B j ≤
        2 * D * sumPrice h a B D d C E := by
  have hs := (Support.ordinary ν W s.positive s.spacing hℓ w L).extend
    z s.spacing s.toScale.mesh_le c x y
  obtain ⟨j, hj⟩ := ht.selection hb hs (mul_pos s.spacing (zero_lt_one.trans_le s.depth))
    (fun _ => Support.shell_room s.spacing hm) hp.1
  have he := sum_uniform (hp.site s hℓ hx hy (by linarith) hb hs ht)
  have hc : (Fintype.card (Grid.Net.Index N.k L) : ℝ) ≤ D := by
    have hd := (card_le_dimension _).trans ht.dimension
    rw [Fintype.card_sum, Nat.cast_add] at hd
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hd
  have hd := (Grid.one_le_dimension _).trans ht.dimension
  refine ⟨j, (add_le_add hj he).trans ?_⟩
  rw [two_mul, add_mul]
  exact add_le_add (le_mul_of_one_le_left (ht.sum_nonneg _) hd)
    (mul_le_mul_of_nonneg_right hc (ht.sum_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
