module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Reading
import Mathlib.Tactic.Abel

/-! Exchange with an ordinary endpoint drawn from either copy.
In the first copy a selected negative end leaves its list. In the
second copy a selected positive end leaves its list instead. In
either case there is exactly one occurrence in the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem cut_append (P Q : List Site) (F : Site → ℝ) :
    legSum (P++Q) F = legSum P F + legSum Q F := by simp [legSum]

def atSites (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : XY.Charge Site)
    (p n : List Site) : ℝ := corr ν (A * labels p / labels n)

local macro "collect_ends" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_div,ofMul_mul]
             abel))

theorem site_exchange (hν : IsFreeBoundaryState β ν)
    (A B : XY.Charge Site) (x : Site) (X Y : List Site)
    (h : A / B = evaluation x * labels X / labels Y) (p n r t : List Site) :
    atSites ν A p n * atSites ν B r t ≤
      cut Y (fun w _ => atSites ν (A * evaluation w / evaluation x) p n *
        atSites ν (B * evaluation x / evaluation w) r t) +
      cut n (fun w q => atSites ν (A / evaluation x) p q *
        atSites ν (B * evaluation x) r (w::t)) +
      cut r (fun w q => atSites ν (A / evaluation x) (w::p) n *
        atSites ν (B * evaluation x) q t) := by
  let U := A * labels p / labels n
  let V := B * labels r / labels t
  have hd : U / V = evaluation x * labels (X++p++t) / labels (Y++n++r) := by
    simp only [labels_append]
    rw [show U / V = A/B * (labels p / labels n) / (labels r / labels t)
      by unfold U V; collect_ends, h]
    collect_ends
  refine (corr_leg hν U V x _ _ hd).trans_eq ?_
  rw [cut_append, cut_append, leg_cut, leg_cut, leg_cut]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply cut_congr
    intro w q _
    unfold U V atSites
    congr 2 <;> collect_ends
  · apply cut_congr
    intro w q hw
    simp only [U,V,atSites,label_remove hw,labels_cons]
    congr 2 <;> collect_ends
  · apply cut_congr
    intro w q hw
    simp only [U,V,atSites,label_remove hw,labels_cons]
    congr 2 <;> collect_ends

private def both (s : ℕ) (P N R S : List Slot)
    (F : List Site → List Site → List Site → List Site → ℝ) : ℝ :=
  sample s P fun p => sample s N fun n => sample s R fun r => sample s S (F p n r)

private theorem both_mono {s : ℕ} {P N R S : List Slot}
    {F G : List Site → List Site → List Site → List Site → ℝ}
    (h : ∀ p n r t, F p n r t ≤ G p n r t) :
    both s P N R S F ≤ both s P N R S G :=
  sample_mono fun _ => sample_mono fun _ => sample_mono fun _ => sample_mono fun _ => h _ _ _ _

private theorem both_product (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (P N R S : List Slot) (A B : XY.Charge Site) :
    both s P N R S (fun p n r t => atSites ν A p n * atSites ν B r t) =
      reading ν s A P N * reading ν s B R S := by
  unfold both
  simp only [mul_sample, sample_mul]
  rfl

private theorem both_left (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (P N R S : List Slot) (A B : XY.Charge Site) :
    both s P N R S (fun p n r t => cut n fun w q =>
      atSites ν A p q * atSites ν B r (w::t)) =
      cut N (fun b Q => reading ν s A P Q * reading ν s B R (b::S)) := by
  unfold both
  simp only [sample_cut, mul_sample, cut_sample, sample_mul]
  apply cut_congr
  intro b Q _
  simp only [mul_avg, sample_mul]
  unfold reading atSites
  simp only [sample_cons, avg_sample]

private theorem both_right (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (P N R S : List Slot) (A B : XY.Charge Site) :
    both s P N R S (fun p n r t => cut r fun w q =>
      atSites ν A (w::p) n * atSites ν B q t) =
      cut R (fun b Q => reading ν s A (b::P) N * reading ν s B Q S) := by
  unfold both
  simp only [sample_cut, mul_sample, cut_sample, avg_mul, sample_mul]
  apply cut_congr
  intro b Q _
  simp only [reading, atSites, sample_cons, avg_sample]
  rfl

theorem exchange (hν : IsFreeBoundaryState β ν) (s : ℕ)
    (A B : XY.Charge Site) (x : Site) (X Y : List Site)
    (h : A / B = evaluation x * labels X / labels Y) (P N R S : List Slot) :
    reading ν s A P N * reading ν s B R S ≤
      cut Y (fun w _ => reading ν s (A * evaluation w / evaluation x) P N *
        reading ν s (B * evaluation x / evaluation w) R S) +
      cut N (fun b Q => reading ν s (A / evaluation x) P Q *
        reading ν s (B * evaluation x) R (b::S)) +
      cut R (fun b Q => reading ν s (A / evaluation x) (b::P) N *
        reading ν s (B * evaluation x) Q S) := by
  rw [← both_product]
  refine (both_mono (site_exchange hν A B x X Y h)).trans_eq ?_
  simp only [both, sample_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (both_left ν s P N R S _ _))
    (both_right ν s P N R S _ _)
  simp only [sample_cut]
  exact cut_congr fun _ _ _ => both_product ν s P N R S _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
