module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! Full-lattice readings with a fixed character and two independent
lists of ordinary ends. The signs are specified by the lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (P N : List Slot) : ℝ :=
  sample s P fun p => sample s N fun n => corr ν (q * labels p / labels n)

def doubles (X Y : List Site) : XY.Charge Site := (labels X / labels Y)^2

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : List Site) (P N : List Slot) : ℝ :=
  reading ν s (doubles X Y) P N

theorem reading_nonneg (hν : IsFreeBoundaryState β ν) (s : ℕ)
    (q : XY.Charge Site) (P N : List Slot) : 0 ≤ reading ν s q P N :=
  sample_nonneg fun _ => sample_nonneg fun _ => corr_nonneg hν _

theorem value_nonneg (hν : IsFreeBoundaryState β ν) (s : ℕ)
    (X Y : List Site) (P N : List Slot) : 0 ≤ value ν s X Y P N :=
  reading_nonneg hν _ _ _ _

theorem value_le_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : List Site) (P N : List Slot) : value ν s X Y P N ≤ 1 := by
  refine le_trans ?_ (sample_const s P 1).le
  apply sample_mono
  intro p
  exact (sample_mono fun n => corr_le_one ν _).trans (sample_const s N 1).le

theorem reading_flip (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (P N : List Slot) : reading ν s q P N = reading ν s q⁻¹ N P := by
  unfold reading
  rw [sample_comm]
  congr 1
  funext n
  congr 1
  funext p
  rw [← corr_inv ν (q * _ / _)]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_inv]
  abel

theorem value_flip (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : List Site) (P N : List Slot) : value ν s X Y P N = value ν s Y X N P := by
  rw [value, reading_flip, value, doubles, ← inv_pow, inv_div, doubles]

@[simp] theorem reading_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) : reading ν s q [] [] = corr ν q := by simp [reading]

@[simp] theorem doubles_nil : doubles [] [] = 1 := by simp [doubles]

theorem reading_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (a : Slot) (P N : List Slot) :
    reading ν s q (a::P) N = avg s a (fun x => reading ν s (q * evaluation x) P N) := by
  simp only [reading, sample_cons, labels_cons, mul_assoc]

theorem reading_neg (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (b : Slot) (P N : List Slot) :
    reading ν s q P (b::N) = avg s b (fun y => reading ν s (q / evaluation y) P N) := by
  simp only [reading, sample_cons, labels_cons, div_mul_eq_div_div, div_mul_eq_mul_div]
  rw [avg_sample]

theorem reading_fixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (q : XY.Charge Site) (P N : List Site) :
    reading ν s q (P.map Slot.fixed) (N.map Slot.fixed) =
      corr ν (q * labels P / labels N) := by
  have h (L : List Site) (F : List Site → ℝ) : sample s (L.map Slot.fixed) F = F L := by
    induction L generalizing F with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, sample_cons, avg_fixed, ih]
  simp only [reading,h]

theorem reading_pair (hν : IsFreeBoundaryState β ν) (s : ℕ) (a b : Slot) :
    reading ν s 1 [a] [b] = avg s a fun x => avg s b fun y => twoPoint ν (x-y) := by
  rw [reading_pos]
  simp only [reading_neg, reading_empty, one_mul, corr_dipole hν]

theorem reading_diagonal (hν : IsFreeBoundaryState β ν) (s : ℕ) (x : Site) :
    reading ν s 1 [.window x] [.fixed x] = magnetic ν s := by
  rw [reading_pair hν, avg_window, magnetic]
  simp only [avg_fixed, add_sub_cancel_left, boxSum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
