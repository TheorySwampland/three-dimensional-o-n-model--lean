module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! Center the microscopic potential by its own word means.
The subtraction cancels from every trial. A block posterior then
has zero mean independently of its input and output alphabets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n N : ℕ} {i : Site} {p : Letters A} {q : Letters B}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {H : Word A m → Law B} {V : Hilbert p} {Y : Hilbert q}

open Feedback (summed)
open Tier (zeroMean)

variable {F : ∀ r, Word A r → ℝ} {d D : ℝ}

theorem Adjoint.mean (h : Adjoint H V Y) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S y, 0 < entries q S y) :
    (Hilbert.sample q hq).law Y = (Hilbert.sample p hp).law V := by
  have ht := h 0 (fun _ => 1)
  have he : lifted H (fun _ : Word B 0 => 1) = fun _ => 1 :=
    funext fun _ => Law.mean_const _ _
  rw [Feedback.expand_one,coarseTest,he,Feedback.expand_one] at ht
  exact ht

theorem block_zero (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hv : (Hilbert.sample p hp).law V = 0) (m : ℕ) :
    (Hilbert.sample p hp).law (blockSum hh m V) = 0 := by
  rw [blockSum_apply,map_sum]
  refine sum_eq_zero fun i _ => ?_
  change ⟪(Hilbert.tests p).one,translate hh i.val V⟫ = 0
  rw [← translate_flip,Meet.Restart.Layer.translate_one]
  exact hv

theorem zero_mean (hp : ∀ S x, 0 < entries p S x) (hd : 0 < d) (hf : Decays p 2 d D F) :
    (Hilbert.sample p hp).law (summed p (zeroMean p F)) = 0 := by
  have ht := (Hilbert.sample p hp).law.hasSum
    (Transport.summed_hasSum (k := 1) hd le_rfl (Tier.zeroMean_decays (by decide) hf))
  refine ht.unique (hasSum_zero.congr_fun fun n => ?_)
  rw [← Meet.Fisher.expand_mean]
  exact (Meet.Bulk.cylinder p (zeroMean p F n)).symm.trans (Tier.zeroMean_mean _ _ _)

variable [Nonempty A] {M C₀ L₀ k : ℕ} {K c : ℝ}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem zero_defect (p : Letters A) (f : ∀ r, Word A r → ℝ)
    (L n : ℕ) (x z : Word A N) :
    Trial.defect p (zeroMean p f) L n x z = Trial.defect p f L n x z := by
  simp only [Trial.defect,Reflect.windowField,Reflect.partialField,zeroMean,sum_sub_distrib,
    sub_sub_sub_cancel_right]

omit [MeasurableSingletonClass A] in
theorem zero_whole (h : Trial.Whole p F M C₀ L₀ K k c) :
    Trial.Whole p (zeroMean p F) M C₀ L₀ K k c := by
  intro L hL R hR D hD ξ hξ
  simp_rw [zero_defect]
  exact h L hL R hR D hD ξ hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
