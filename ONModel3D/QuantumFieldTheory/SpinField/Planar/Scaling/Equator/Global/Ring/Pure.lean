module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box

/-! The outer complement exists only in the finite pure box. The plane limit uses fixed windows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Pure

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Arm.Opening Arm.Buffer

open UniqueCFT.Entropy.Partition

theorem complement {Ω A C X : Finset Sweep.Site} {R : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    (h : Law Ω R) (hA : A ⊆ Ω) (hC : C ⊆ Ω) (hX : X ⊆ Ω)
    (hAC : Disjoint A C) (hAX : Disjoint A X) (hCX : Disjoint C X) :
    Finite.fee (R ∅) A C X = cmi (R ∅) A C (Ω \ (A ∪ C ∪ X)) := by
  have hp : PureOn (R ∅) Ω := by simpa using h.pure ∅ (Finset.empty_subset Ω)
  have he : R ∅ (C ∪ (Ω \ (A ∪ C ∪ X))) = R ∅ (A ∪ X) :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  have hf : R ∅ (A ∪ C ∪ (Ω \ (A ∪ C ∪ X))) = R ∅ X :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  rw [Finite.fee,cmi,he,hf]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ι : Type*} [Fintype ι] {A C X : Set ℂ} {P H B : ι → Set ℂ}

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (hx : Sweep.Window X)
    (hp : ∀ i, Sweep.Window (P i)) (hh : ∀ i, Sweep.Window (H i)) (hb : ∀ i, Sweep.Window (B i))
    {c : ℝ}
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      Finite.fee (Plane.record n ∅) (sites ω A) (sites ω C) (sites ω X) ≤
        3*c + ∑ i, Finite.fee (Plane.record n ∅) (sites ω (P i)) (sites ω (H i)) (sites ω (B i))) :
    price (Plane.entropy ν) A C X ≤ 3*c + ∑ i, price (Plane.entropy ν) (P i) (H i) (B i) := by
  have hbox := Plane.box hν
  let F (i : ι) := reading (Plane.entropy ν) (P i) (H i) (B i)
  have hω (ω : Circle × ℂ) :
      Finite.fee (Plane.entropy ν) (sites ω A) (sites ω C) (sites ω X) ≤
        3*c + ∑ i, F i ω := by
    apply le_of_tendsto_of_tendsto _ _ (h ω)
    · exact Finite.tendsto hbox _ _ _
    exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ =>
      Finite.tendsto hbox (sites ω (P i)) (sites ω (H i)) (sites ω (B i)))
  have hm (i : ι) := mean (Plane.entropy ν) (hp i) (hh i) (hb i)
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) Sweep.law := (hm i).1
  have hconst := integrable_const (μ := Sweep.law) (3*c)
  obtain ⟨hl,he⟩ := mean (Plane.entropy ν) ha hc hx
  rw [← he]
  refine (integral_mono hl
    (hconst.add (integrable_finsetSum _ hi)) hω).trans_eq ?_
  rw [integral_add' hconst (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => (hm i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Pure
end
