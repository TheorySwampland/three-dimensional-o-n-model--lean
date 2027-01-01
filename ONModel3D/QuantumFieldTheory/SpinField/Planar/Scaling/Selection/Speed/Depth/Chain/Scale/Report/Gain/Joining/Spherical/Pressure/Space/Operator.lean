module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Read

/-! Only a linear estimate per original support is needed for the
true derivative. Each parent counts its own children, with no volume
factor for the rest of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Vacuum g c a ι d N D} {p : Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

namespace Label

variable [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

variable {i : Finset g.X}

theorem operator {M U : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ U)
    (hn : ∀ y, ((below s.parent y).card:ℝ) ≤ U)
    (hp : ∀ i ∈ c.live, ∀ x, ∑ j ∈ index r i, ‖b.value o j x‖ ≤
      M * ‖c.atSet ℂ G i (ι x)‖) :
    ‖(b.combine o ht hs).derivative 0‖ ≤ M*U := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm hu)
  intro x
  rw [b.read_sum o ht hs]
  refine (Cauchy.apply_le o.π o.contract _).trans ?_
  have hs' (i) (_ : i ∈ c.live) (j) (hj : j ∈ index r i) : r.site j ∈ d'.live := by
    rw [o.live]
    exact site hj
  refine (columns d' hm hu hn hs' (fun _ _ _ hj _ hy => projects (s := s) hj hy)
    (fun j => b.value o j x) (ι x) (fun i hi => hp i hi x)).trans ?_
  rw [mul_comm M U,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Cauchy.apply_le ι v.contract x) hm) hu

theorem slope {M U : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ U) (hl : M*U ≤ L-1)
    (hn : ∀ y, ((below s.parent y).card:ℝ) ≤ U)
    (hp : ∀ i ∈ c.live, ∀ x, ∑ j ∈ index r i, ‖b.value o j x‖ ≤
      M * ‖c.atSet ℂ G i (ι x)‖) :
    ‖(b.combine o ht hs).first‖ ≤ L-1 := by
  rw [← Layer.Combine.first_eq _ (b.raw o ht hs)]
  exact (b.operator o ht hs hm hu hn hp).trans hl

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
