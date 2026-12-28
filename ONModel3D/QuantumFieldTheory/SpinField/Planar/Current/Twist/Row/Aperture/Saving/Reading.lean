module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Result

/-! The finite graph uses the exact endpoint windows of the contact
test. A pair of time marks must lie away from the initial ball and
from one another. Singles and pairs are counted separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge
open Scaling.Record
open Contact (Annulus)
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

abbrev Cell (N : ℕ) := ↥(box N)

def rim (V : Annulus) (N j : ℕ) (x : Site) :=
  Finset.univ.filter fun i : Cell N =>
    i.val ∈ box (2^j) ∧ ‖i.val-x‖ ∈ Set.Icc (V.a/2 * 2^j) ((V.A+V.a/2)*2^j)

def ends (V : Annulus) (N j : ℕ) (x : Site) :=
  rim V N j x ×ˢ rim V N j x

def mean (ν : State) (V : Annulus) (N j : ℕ) (x y : Site)
    (F : Cell N × Cell N → Cell N × Cell N → ℝ≥0∞) :=
  ENNReal.ofReal (Contact.unit ν j)^2 *
    ∑ U ∈ ends V N j x, ∑ W ∈ ends V N j y, F U W

def ball {N : ℕ} (x : Site) (L : ℝ) (i : Cell N) := dist i.val x < L

def band {N : ℕ} (x : Site) (r S : ℝ) :=
  Finset.univ.filter fun i : Cell N => r ≤ dist i.val x ∧ dist i.val x < S

def separated {N : ℕ} (x : Site) (r S m : ℝ) : Test (Cell N) :=
  fun q p s =>
    m ≤ ∑ i ∈ band (N := N) x r S, (q i - p i) ∧
    m ≤ ∑ i ∈ band (N := N) x r S, (p i - s i) ∧
    m^2 ≤ ∑ i ∈ band (N := N) x r S,
      ∑ b ∈ (band (N := N) x r S).filter (fun b => r ≤ dist i.val b.val),
        (q i - p i) * (p b - s b)

variable {N : ℕ} {x : Site} {r S m L : ℝ}

theorem measurable_separated :
    MeasurableSet {z : (Cell N → ℝ) × (Cell N → ℝ) × (Cell N → ℝ) |
      separated x r S m z.1 z.2.1 z.2.2} := by
  apply IsClosed.measurableSet
  simp only [separated,Set.ofPred_and]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))

theorem separated_mul (hl : L ≤ r) {q p s v : Cell N → ℝ}
    (hv : ∀ i, ¬ ball x L i → v i = 1) (h : separated x r S m q p s) :
    separated x r S m (q*v) (p*v) (s*v) := by
  have he (i : Cell N) (hi : i ∈ band x r S) : v i = 1 :=
    hv i (not_lt.mpr (hl.trans (Finset.mem_filter.mp hi).2.1))
  refine ⟨h.1.trans_eq ?_,h.2.1.trans_eq ?_,h.2.2.trans_eq ?_⟩
  · exact Finset.sum_congr rfl fun i hi => by simp only [Pi.mul_apply, he i hi, mul_one]
  · exact Finset.sum_congr rfl fun i hi => by simp only [Pi.mul_apply, he i hi, mul_one]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun b hb => by
    simp only [Pi.mul_apply, he i hi, he b (Finset.mem_filter.mp hb).1, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
end
