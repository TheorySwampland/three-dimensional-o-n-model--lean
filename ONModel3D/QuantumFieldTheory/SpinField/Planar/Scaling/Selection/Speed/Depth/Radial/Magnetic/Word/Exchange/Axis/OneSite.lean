module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.PhysicalMass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Mass

/-! Evaluate the point kernel and the singleton block kernel at a given physical field. The latter reads the actual successor sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (combine one child grouped)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Meet.Mixing.Private (observe)
open Survey (axis)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {ν : ProbabilityMeasure Ω} {S : Finset Site} {L m D : ℕ}
    {P : Sensor A 0 L} {Q : Sensor A 0 (combine m L)}
    {K : Reference.Channel (width m) A} {x : Site}

theorem component [DecidableEq I] (p : I → Law A) (u : I) (f : A → ℝ) :
    (Law.array p).mean (fun z => f (z u)) = (p u).mean f := by
  let g (i : I) := if i = u then f else fun _ : A => (1:ℝ)
  have he (v : I → A) : f (v u) = ∏ i, g i (v i) := by
    rw [Fintype.prod_eq_single u (fun i h => by simp [g,h]),show g u = f from ite_eq_left rfl]
  rw [funext he,Law.array_factor,Fintype.prod_eq_single u (fun i h => by simp [g,h])]
  rw [show g u = f from ite_eq_left rfl]

theorem point_value (P : Sensor A 0 L) (u : ↥S) (f : A → ℝ) (σ : Ω) :
    (Expense.pointKernel A u).value P f σ = (P.read σ u.val).mean f := by
  rw [Kernel.value_eq]
  simp only [Expense.pointKernel,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true]
  exact Magnet.private_sign P (fun _ => f) u σ

variable [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 1200000 in
theorem block_value (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)
    (h : Entry.support K (0,{x}) ⊆ S) (f : A → ℝ) (σ : Ω) :
    (Entry.sample K _ h).value P (fun z => f (z ⟨x,mem_singleton_self x⟩)) σ =
      ((one P m (Meet.Terminal.rule hc)).output.read σ x).mean f := by
  rw [Kernel.value_eq,Survey.finite_observe]
  change _ = (((grouped P m).read σ x).bind (Meet.Terminal.rule hc x)).mean f
  rw [Law.bind_mean]
  have hi : Function.Injective (child m x) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    (Survey.restricted (reader P) σ (child m x) hi (fun z => (Meet.Terminal.rule hc x z).mean f))
  let p := fun i : ↥({x} : Finset Site) =>
    K.rule (fun a => y (width m • i.val + a.val))
  change (Law.array p).mean (fun z => f (z ⟨x,mem_singleton_self x⟩)) = _
  exact component p ⟨x,mem_singleton_self x⟩ f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
