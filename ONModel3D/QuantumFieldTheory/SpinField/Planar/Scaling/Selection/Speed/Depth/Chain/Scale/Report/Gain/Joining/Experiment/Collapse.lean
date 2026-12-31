module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Marginal

/-! One finite family may be constructed by summing out unpriced layers.
In that case the sensor matching requirement holds by construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

variable {R : Layout m} {k : ℕ} {r : Rows L B} {v : Rows R B}
    {t : Balance.Track B ρ J b G} {h : Extends L R k}


namespace Rows

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem array_measurable {X W : Type} [Fintype X] [DecidableEq X] [MeasurableSpace W]
    (F : W → X → Law B) (h : ∀ i b, Measurable (fun η => (F η i).mass b))
    (y : X → B) : Measurable fun η => (Law.array (F η)).mass y :=
  Finset.measurable_fun_prod _ fun _ _ => h _ _

private theorem bind_measurable {X Y W : Type} [Fintype X] [Fintype Y] [MeasurableSpace W]
    (P : W → Law X) (H : X → Law Y) (h : ∀ x, Measurable fun η => (P η).mass x)
    (y : Y) : Measurable fun η => ((P η).bind H).mass y := by
  simp_rw [Law.bind_mass]
  exact Finset.measurable_fun_sum _ fun x _ => (h x).mul measurable_const

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
set_option maxHeartbeats 900000 in
theorem output_measurable (v : Rows R B) (H : Word B m → Law B) (i : ℕ)
    (z : Site) (y : B) : Measurable fun ξ => (v.output H ξ i z).mass y := by
  induction i generalizing z y with
  | zero =>
    simp only [output]
    refine bind_measurable (fun ξ => v.start H ξ z) H ?_ y
    intro w
    by_cases hz : z ∈ R.leaf
    · simp only [start,dite_eq_left hz]
      exact array_measurable _ (v.measurable ⟨z,hz⟩) _
    simp only [start,dite_eq_right hz]
    exact measurable_const
  | succ i ih =>
    simp only [output]
    exact bind_measurable _ _ (array_measurable _ (fun _ => ih _)) _

def collapse (v : Rows R B) (L : Layout m) (k : ℕ) (H : Word B m → Law B)
    {π : Pattern 2 L.region → Pattern 2 R.region} (hπ : Measurable π) : Rows L B where
  sensor z d η := v.output H (π η) k (R.down k z.val d)
  measurable _ _ _ := (v.output_measurable _ _ _ _).comp hπ
  rule i := v.rule (k+1+i)

open LayerBridge.Exterior (read)

theorem collapse_projects {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (t : Balance.Track B ρ J b G) (p : Prices L B) (hν : IsFreeBoundaryState betaChi ν)
    (h : Extends L R k) (hl : R.Separate) (v : Rows R B)
    (ha : ∀ z ∈ L.leaf, v.rule k z = ρ.kernel)
    {π : Pattern 2 L.region → Pattern 2 R.region} (hπ : Measurable π)
    (he : ∀ σ, π (read L.region σ) = read R.region σ) :
    Projects (v.restart t p.atLayer k hν)
      ((v.collapse L k ρ.kernel hπ).volume t p hν) (h.project b) := by
  refine h.projects t p hν hl ⟨ha,fun _ _ _ => rfl⟩ ?_
  intro σ z d
  change _ = (v.output ρ.kernel (π (read L.region σ)) k (R.down k z.val d))
  rw [he]

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
