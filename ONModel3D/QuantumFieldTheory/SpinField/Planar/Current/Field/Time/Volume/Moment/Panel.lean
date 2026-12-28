module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Subset

/-! Apply the approximate-interior moment bound to every dyadic
subcell of one frame. The enclosing frame costs a fixed factor
at each prescribed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)
open Twist.Row

variable {S : Arrival} {k i j : ℕ} {A : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C : ℝ}

def Panel (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (j : ℕ) (C : ℝ) (S : Arrival) (k : ℕ) : Prop :=
  ∀ (o : Site) (i : ℕ), block o i ⊆ frame S.o k →
    Relative.row (Relative.clock S.P) (law S) (block o i) j ≤
      C * duration ν ρ i ^ j * Relative.mass (law S) (block o i)

theorem panel (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ S : Arrival, Intact S k →
      Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ →
        Panel ν ρ j C S k := by
  obtain ⟨C,hC,h⟩ := Retain.Weak.moments hν hρ hr j
  refine ⟨C,hC,fun k => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := h (5+k)
  refine ⟨δ,hδ,?_⟩
  intro T u ht o i hb
  let _ : ∀ t, IsFiniteMeasure (law T t) := u.finite
  exact hd u.flow ht (Retain.Weak.subscale hb) hb

theorem Panel.first (h : Panel ν ρ 1 C S k) :
    Relative.First ν ρ (Relative.clock S.P) (law S) (frame S.o k) C := by
  intro o i hb
  simpa only [pow_one, mul_comm (Relative.mass (law S) (block o i))] using h o i hb

theorem Panel.full (h : Panel ν ρ j C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) :
    Relative.row (Relative.clock S.P) (law S) (frame S.o k) j ≤
      (C * ((2:ℝ)^5)^(3*j)) * duration ν ρ k ^ j * S.row k := by
  have he := h (base S.o k) (5+k) (Finset.Subset.refl _)
  rw [← u.mass, pow_mul, mul_assoc C]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Relative.mass_nonneg _ _))
  rw [← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (duration_pos hν ρ _).le
    (Relative.duration_grow hν hρ k 5) j) hC

theorem Intact.read_le (u : Intact S k) (ha : A ⊆ frame S.o k) (j : ℕ) :
    (∑ t ∈ A, see S.graph S.q S.a (S.P t)
      (fun r => Label.clock S.q A S.P r ^ j)) ≤
        Relative.row (Relative.clock S.P) (law S) (frame S.o k) j := by
  let F := Relative.clock S.P
  let _ : ∀ t, IsFiniteMeasure (law S t) := u.finite
  rw [Relative.row]
  refine le_trans (b := ∑ t ∈ A, F.power (law S t) (frame S.o k) j)
    (Finset.sum_le_sum fun t _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg ha fun t _ _ => F.power_nonneg _ _ _)
  rw [u.power ha]
  refine integral_mono (F.integrable_power _ _ _) (F.integrable_power _ _ _) fun r =>
    pow_le_pow_left₀ (F.nonneg A r) ?_ _
  exact Finset.sum_le_sum_of_subset_of_nonneg ha fun x _ _ => (F.bound x r).1

theorem Panel.read (h : Panel ν ρ j C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) :
    (∑ b ∈ box (3*2^k), see S.graph S.q S.a (S.P b)
      (fun r => Label.clock S.q (box (3*2^k)) S.P r ^ j)) ≤
      (C * ((2:ℝ)^5)^(3*j)) * duration ν ρ k ^ j * S.row k :=
  (u.read_le u.inside j).trans (h.full u hν hρ hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
