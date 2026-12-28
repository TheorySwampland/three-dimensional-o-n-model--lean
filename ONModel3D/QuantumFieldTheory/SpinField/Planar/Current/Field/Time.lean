module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

/-! Three-scale time comparison on the original periodic graph
at the susceptibility threshold. The ordinary and field clocks
give the same record bound, hence the uniform single-root test
and a strictly superlinear power of the ordinary box sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time

open MeasureTheory NonGaussian
open Twist.Row (SingleRoot)
open Twist.Row.Region
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices)
open Suffix (Bound logPrice relative)

variable {l : ℕ} {p C₀ α ε : ℝ}

theorem envelope (hp : 1 < p) (hp' : p < 2) (hC : 1 ≤ C₀) :
    Clock.Envelope p C₀ :=
  envelope_of Average.average hp hp' hC (Volume.growth hp hp' (zero_lt_one.trans_le hC))

theorem time (hα : 0 < α) (hα' : α < 1/2) (hε : 0 < ε) :
    ∃ r ≥ 4, ∃ B ≥ 1, Suffix.Time (logPrice r) relative
      (indices (Budget.dyadicLog (X betaChi)) (1+α)) ε B 0 := by
  have hU : 1 ≤ (2:ℝ)^(1+α) := Real.one_le_rpow one_le_two (by positivity)
  exact Clock.time hα hα' hε
    (envelope (by linarith) (by linarith) (hU.trans (le_max_left ..)))

/-- The record may have an additive error in its dyadic history.
Its coefficient in the logarithmic price can be arbitrarily small. -/
theorem control (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/2) :
    Suffix.Control l α := by
  refine Scan.control hl hα hα' fun ε hε => ?_
  obtain ⟨r,hr,B,hB,ht⟩ := time hα hα' hε
  exact ⟨r,hr,B,hB,0,ht⟩

theorem bound (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/12) : Bound l α :=
  (control hl hα (by linarith only [hα'])).bound

theorem complete (hl : 4 ≤ l) :
    (∀ ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState betaChi ν →
      SingleRoot ν) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+δ) C s := by
  obtain ⟨α,hα,hα',h⟩ := Twist.Row.Completion.complete hl
  obtain ⟨hr,C,hC,hg⟩ := h (bound hl hα hα')
  exact ⟨hr,3*α,C,by positivity,hC,hg⟩

theorem singleRoot {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : SingleRoot ν :=
  (complete (le_refl 4)).1 ν hν

theorem growth :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+δ) C s :=
  (complete (le_refl 4)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time
