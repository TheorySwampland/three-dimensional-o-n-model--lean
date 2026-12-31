module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Block

/-! Forget the private part and recover each fine letter, including
the degenerate block of radius zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

open Recovery.Layer.Band.Tree (combine group grid index_iff)
open History (Stage)
open scoped RealInnerProductSpace

variable {U : Type} [Fintype U] {K : Word A m → Law U} {b : U → B}
    {H : Word A m → Law B} {l : List (Stage (Word A m × U))}

def ungroup (x : Word (Word A m × U) N) := (group A N m).symm (Prod.fst ∘ x)

omit [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ungroup_local {r : ℕ} {v : Site} (hv : v ∈ box m) (x z : Word (Word A m × U) N)
    (he : ∀ i : ↥(box N), i.val ∈ box (2*r+2) → x i = z i)
    (i : ↥(box (combine N m))) (hi : i.val ∈ StatisticalMechanics.move v (box r)) :
    ungroup x i = ungroup z i := by
  let j := ((grid N m).symm i).1
  have hj : j.val ∈ box (2*r+2) := index_iff.mpr
    (move_inside hv ((show m+r ≤ m+(2*r+2) by omega).trans (child_room m (2*r+2))) hi)
  exact congrFun (congrArg Prod.fst (he j hj)) ((grid N m).symm i).2

theorem ungroup_image (hp : ∀ S x, 0 < entries p S x) (K : Word A m → Law U) (N : ℕ) :
    Image (historyLaw hp K N) (table p hp (box (combine N m))) ungroup := by
  refine Image.of_mean fun g => ?_
  refine ((tape_first (blockTable p hp m N) K).mean (g ∘ (group A N m).symm)).trans ?_
  rw [← (block_image p hp m N).mean]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem record_test (hp : ∀ S x, 0 < entries p S x)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (V : Hilbert p) (g : Word B N → ℝ) :
    (historyLaw hp K N).mean (fun x => g (terminal (b ∘ Prod.snd) x) *
      readAt hp (combine N m) V (ungroup x)) = ⟪coarseTest p H g,V⟫ := by
  refine Eq.trans ?_ ((Hilbert.sample p hp).test_inner _ (lifted H g) V).symm
  rw [historyLaw,tape_mean,← (block_image p hp m N).mean,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  let w := group A N m x
  change entries p _ x * (batch K w).mean
    (fun y => g (b ∘ y) * readAt hp (combine N m) V ((group A N m).symm (group A N m x))) = _
  rw [Equiv.symm_apply_apply,Law.mean_mul_const,(batch_image hK w).mean g,mul_left_comm]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
