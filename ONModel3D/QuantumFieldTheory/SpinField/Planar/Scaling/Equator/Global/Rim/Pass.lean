module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box

/-! # From finite-box slit inequalities to averaged plane costs

Each placement may have its own volume threshold. Pass to the limit
before integrating, so only the fixed windows need measurability.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Pass

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Arm.Opening Arm.Slot Arm.Buffer

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A C T P H B Q J D : Set ℂ}

private theorem integrable (S : Finset Sweep.Site → ℝ) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (ht : Sweep.Window T) :
    Integrable (fun ω => cmi S (sites ω A) (sites ω C) (sites ω T)) Sweep.law := by
  simp only [cmi, ← sites_union ha.bounded hc.bounded, ← sites_union hc.bounded ht.bounded,
    ← sites_union (ha.union hc).bounded ht.bounded]
  exact (((integrable_sites S (ha.union hc)).add
    (integrable_sites S (hc.union ht))).sub (integrable_sites S hc)).sub
      (integrable_sites S ((ha.union hc).union ht))

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hp : Sweep.Window P) (hh : Sweep.Window H) (hb : Sweep.Window B)
    (hq : Sweep.Window Q) (hj : Sweep.Window J) (hd : Sweep.Window D)
    {c : ℝ}
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      cmi (Plane.record n ∅) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + Finite.fee (Plane.record n ∅) (sites ω P) (sites ω H) (sites ω B) +
          Finite.fee (Plane.record n ∅) (sites ω Q) (sites ω J) (sites ω D)) :
    charge (Plane.entropy ν) A C T ≤ 3*c + price (Plane.entropy ν) P H B +
      price (Plane.entropy ν) Q J D := by
  have hbox := Plane.box hν
  have hω (ω : Circle × ℂ) :
      cmi (Plane.entropy ν) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + reading (Plane.entropy ν) P H B ω + reading (Plane.entropy ν) Q J D ω := by
    apply le_of_tendsto_of_tendsto _ _ (h ω)
    · exact (((hbox.read _).add (hbox.read _)).sub (hbox.read _)).sub (hbox.read _)
    exact (tendsto_const_nhds.add (Finite.tendsto hbox _ _ _)).add (Finite.tendsto hbox _ _ _)
  obtain ⟨h₁,e₁⟩ := mean (Plane.entropy ν) hp hh hb
  obtain ⟨h₂,e₂⟩ := mean (Plane.entropy ν) hq hj hd
  have hi := integrable_const (μ := Sweep.law) (3*c)
  refine (integral_mono (integrable _ ha hc ht) ((hi.add h₁).add h₂) hω).trans_eq ?_
  rw [integral_add' (hi.add h₁) h₂, integral_add' hi h₁, e₁, e₂]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Pass
end
