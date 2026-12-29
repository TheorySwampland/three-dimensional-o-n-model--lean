module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box

/-! # Pass the whole finite record of a cut to the infinite plane

Each placement may have its own volume threshold. Pass to the limit
before integrating, so only the fixed windows need measurability.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Pass

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Arm.Opening Arm.Slot Arm.Buffer

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ι : Type*} [Fintype ι] {A C T : Set ℂ} {P H B : ι → Set ℂ}

private theorem integrable (S : Finset Sweep.Site → ℝ) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (ht : Sweep.Window T) :
    Integrable (fun ω => cmi S (sites ω A) (sites ω C) (sites ω T)) Sweep.law := by
  simp only [cmi, ← sites_union ha.bounded hc.bounded, ← sites_union hc.bounded ht.bounded,
    ← sites_union (ha.union hc).bounded ht.bounded]
  exact (((integrable_sites S (ha.union hc)).add
    (integrable_sites S (hc.union ht))).sub (integrable_sites S hc)).sub
      (integrable_sites S ((ha.union hc).union ht))

/-- First send the finite box to the plane for each common placement.
Then the total port reading is a finite sum of integrable readings. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hp : ∀ i, Sweep.Window (P i)) (hh : ∀ i, Sweep.Window (H i)) (hb : ∀ i, Sweep.Window (B i))
    {c : ℝ}
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      cmi (Plane.record n ∅) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + ∑ i, Finite.fee (Plane.record n ∅) (sites ω (P i)) (sites ω (H i)) (sites ω (B i))) :
    charge (Plane.entropy ν) A C T ≤ 3*c + ∑ i, price (Plane.entropy ν) (P i) (H i) (B i) := by
  have hbox := Plane.box hν
  let F (i : ι) := reading (Plane.entropy ν) (P i) (H i) (B i)
  have hω (ω : Circle × ℂ) :
      cmi (Plane.entropy ν) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + ∑ i, F i ω := by
    apply le_of_tendsto_of_tendsto _ _ (h ω)
    · exact (((hbox.read _).add (hbox.read _)).sub (hbox.read _)).sub (hbox.read _)
    exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ =>
      Finite.tendsto hbox (sites ω (P i)) (sites ω (H i)) (sites ω (B i)))
  have hm (i : ι) := mean (Plane.entropy ν) (hp i) (hh i) (hb i)
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) Sweep.law := (hm i).1
  have hconst := integrable_const (μ := Sweep.law) (3*c)
  refine (integral_mono (integrable _ ha hc ht)
    (hconst.add (integrable_finsetSum _ hi)) hω).trans_eq ?_
  rw [integral_add' hconst (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => (hm i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Pass
end
