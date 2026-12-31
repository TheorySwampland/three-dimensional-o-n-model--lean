module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tower

/-! Keep the whole input block when combining two adjoints. A terminal sum is
identified by all its finite tests before its moment bound is taken. -/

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

theorem adjoint_block (h : Homogeneous p) (h' : Homogeneous q)
    (a : Adjoint H (blockSum h r V) Y)
    (b : Adjoint K (blockSum h' m Y) Z) :
    Adjoint (merge H K) (blockSum h (combine m r) V) Z := by
  refine adjoint_merge ?_ b
  intro N g
  rw [blockSum_apply,double_block h m r,inner_sum,inner_sum]
  exact sum_congr rfl fun d _ => a.translated h h' g d.val

omit [Nonempty A] in
theorem split_block {h : Homogeneous p} (a : Adjoint H (blockSum h r V) Y) (hq : ∀ S x, 0 < entries q S x)
    (F : ↥(box r) → Hilbert q) (hf : ∀ i, Adjoint H (translate h i.val V) (F i)) :
    Y = ∑ i, F i := by
  have he (n : ℕ) (g : Word A n → ℝ) :
      ⟪(Hilbert.tests q).expand (box n) g,Y - ∑ i, F i⟫ = 0 := by
    rw [inner_sub_right,inner_sum,a n g,blockSum_apply,inner_sum]
    exact sub_eq_zero.mpr (sum_congr rfl fun i _ => (hf i n g).symm)
  let W := Y - ∑ i, F i
  have ht : Tendsto (fun n => ⟪Tier.lo hq n W,W⟫) atTop (𝓝 ⟪W,W⟫) :=
    (full_localize hq W).inner tendsto_const_nhds
  refine sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique ht
    (tendsto_const_nhds.congr fun n => ?_)))
  rw [← Joining.Transport.expand_reading]
  exact (he n _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
