module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint

/-! Collapse consecutive, possibly different, independent updates into one
finite rule. The adjoint and the law use the same composite kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Recovery.Layer.Band (Tree)
open Tree (combine group)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Joining.Projection (Adjoint coarseTest lifted)
open scoped RealInnerProductSpace Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r m n : ℕ} {p q u : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hu : ∀ S x, 0 < entries u S x}
    {H : Word A r → Law A} {K : Word A m → Law A}
    {V : Hilbert p} {Y : Hilbert q} {Z : Hilbert u}

def merge (H : Word A r → Law A) (K : Word A m → Law A) : Word A (combine m r) → Law A :=
  Tree.merge (fun _ => H) (fun _ => K) 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_merge (H : Word A r → Law A) (K : Word A m → Law A) (g : Word A n → ℝ)
    (x : Word A (combine (combine n m) r)) :
    lifted (merge H K) g (Tree.resize (Tree.combine_assoc n m r) x) =
      lifted H (lifted K g) x := by
  change (Tree.transition (N := n) (Tree.merge (fun _ => H) (fun _ => K))
    (Tree.resize (Tree.combine_assoc n m r) x)).mean g = _
  rw [Tree.transition_resize,Law.bind_mean]
  rfl

omit [Nonempty A] in
private theorem expand_resize {i j : ℕ} (e : i = j) (g : Word A j → ℝ) :
    (Hilbert.tests p).expand (box j) g =
      (Hilbert.tests p).expand (box i) (g ∘ Tree.resize e) := by
  subst j
  rfl

theorem test_merge (p : Letters A) (H : Word A r → Law A) (K : Word A m → Law A)
    (g : Word A n → ℝ) :
    coarseTest p (merge H K) g = coarseTest p H (lifted K g) := by
  rw [coarseTest,expand_resize (Tree.combine_assoc n m r)]
  exact congrArg ((Hilbert.tests p).expand _) (funext (lift_merge H K g))

theorem adjoint_merge (a : Adjoint H V Y) (b : Adjoint K Y Z) :
    Adjoint (merge H K) V Z := by
  intro n g
  rw [b n g,test_merge]
  exact a _ (lifted K g)

omit [Nonempty A] in
private theorem table_resize {i j : ℕ} (e : i = j) (g : Word A j → ℝ) :
    (table p hp (box j)).mean g = (table p hp (box i)).mean (g ∘ Tree.resize e) := by
  subst j
  rfl

omit [Nonempty A] in
theorem reports_mean (h : Tile.Reports hp hq H) (g : Word A n → ℝ) :
    (table p hp (box (combine n r))).mean (lifted H g) = (table q hq (box n)).mean g := by
  rw [← h n,Law.bind_mean,← (block_image p hp r n).mean]
  rfl

set_option maxHeartbeats 800000 in
theorem reports_merge (h : Tile.Reports hp hq H) (k : Tile.Reports hq hu K) :
    Tile.Reports hp hu (merge H K) := by
  intro n
  ext y
  let g : Word A n → ℝ := fun z => if z = y then 1 else 0
  have he (P : Law (Word A n)) : P.mean g = P.mass y := by
    simp [g,Law.mean]
  have hm := (reports_mean h (lifted K g)).trans (reports_mean k g)
  have hf : lifted H (lifted K g) =
      lifted (merge H K) g ∘ Tree.resize (Tree.combine_assoc n m r) :=
    (funext (lift_merge H K g)).symm
  rw [hf,← table_resize] at hm
  rw [← he,← he,Law.bind_mean,← (block_image p hp (combine m r) n).mean]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
