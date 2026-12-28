module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Cell
import Mathlib.Tactic.Positivity

/-! Local magnetic windows and their private letter reports.
The hypothesis on the magnetic law is only required on one
cluster law, with its own normalization and dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

open Reference Critical NonGaussian Stress QFTInfra.Foundation MeasureTheory
open Recovery.Smooth.Exterior Finset
open scoped Classical

variable {A : Type} [Fintype A] {U : Reader A} {W : Set (Point 2)}

def Local (U : Reader A) : Prop :=
  ∀ a, Measurable[information (core 1)] (fun ω => (U.law ω).mass a)

theorem transport (i : Site) (hW : Metric.closedBall (Ball.origin i) 1 ⊆ W) :
    @Measurable (Field 2) (Field 2) (information W) (information (core 1))
      (fun ω => ω.comp (Reference.translate i)) := by
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information W
  apply Measurable.of_eval
  intro f
  apply evaluate (U := W) (f := Reference.translate i f.val)
  intro x hx
  rw [Reference.translate,SchwartzMap.compSubConstCLM_apply]
  refine f.property _ fun hm => hx (hW ?_)
  rw [Metric.mem_closedBall,dist_eq_norm]
  have he : Ball.origin i = fun j => (i j : ℝ) := by
    funext j
    simp [Ball.origin,Recovery.location]
  rw [he]
  exact hm

theorem Local.read (hU : Local U) (i : Site) (hW : Metric.closedBall (Ball.origin i) 1 ⊆ W)
    (a : A) : Measurable[information W] (fun ω => (U.sensor.read ω i).mass a) :=
  (hU a).comp (transport i hW)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {Δ : ℝ}

theorem Local.bound (hU : Local U)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S p) (hc : ConformalLaw μ Δ) :
    Bound (U.sensor.draw μ) 4200 := by
  intro n D hD hn V f g hf hg
  have hr : 0 < 1+(n:ℝ) := by positivity
  have hm := Ball.cluster hν hS hμ hc hr (Nat.cast_pos.mpr hD)
  rw [add_comm (n:ℝ) 1]
  refine Private.cross U.sensor μ V hf hg (disjoint hn.le _) (by positivity)
    (hm _ _ ?_ ?_ (Private.memLp _ _ _ _) (Private.memLp _ _ _ _))
  · refine @Private.local_read A (Field 2) _ (information (core (1+(n:ℝ)))) V U.sensor.read
      (Classical.choice μ.nonempty) _ _ hf fun i hi => hU.read _ ?_
    intro x hx
    exact Ball.cells_inner (Set.Subset.refl (box n : Set Site))
      (Set.mem_iUnion₂.mpr ⟨i.val,(mem_filter.mp hi).2,hx⟩)
  refine @Private.local_read A (Field 2) _ (information (outside D)) V U.sensor.read
    (Classical.choice μ.nonempty) _ _ hg fun i hi => hU.read _ ?_
  intro x hx
  have he : i.val ∉ box D := fun hy => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hy⟩)
  exact Ball.cells_outer (Set.Subset.refl (box D : Set Site)ᶜ)
    (Set.mem_iUnion₂.mpr ⟨i.val,he,hx⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing
