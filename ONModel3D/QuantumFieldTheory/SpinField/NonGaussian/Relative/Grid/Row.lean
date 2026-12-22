module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Lower

/-! Averaging over true terminal sites cancels the volume divisor
in the per-endpoint bound. Lower moments use the very same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
  [∀ t, IsFiniteMeasure (μ t)] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {B A : Finset Site} {o : Site} {ρ K Z C U : ℝ} {m n j i k : ℕ}

def incoming (μ : Site → Measure Ω) (t : Site) := (μ t).real Set.univ
def mass (μ : Site → Measure Ω) (B : Finset Site) := ∑ t ∈ B, incoming μ t
def row (F : Clock Ω) (μ : Site → Measure Ω) (B : Finset Site) (k : ℕ) :=
  ∑ t ∈ B, F.power (μ t) B k

theorem mass_nonneg (μ : Site → Measure Ω) (B : Finset Site) : 0 ≤ mass μ B :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem lower (hU : 0 < U) (hk : k ≤ m) (h : row F μ B m ≤ mass μ B * U^m) :
    row F μ B k ≤ 2 * mass μ B * U^k := by
  have hu (t : Site) :
      U^m * F.power (μ t) B k ≤ incoming μ t * (U^m * U^k) + U^k * F.power (μ t) B m := by
    have hh := integral_mono ((F.integrable_power (μ t) B k).const_mul (U^m))
      ((integrable_const (U^m * U^k)).add ((F.integrable_power (μ t) B m).const_mul (U^k)))
      (fun s => lower_point (F.nonneg B s) hU hk)
    simp only [Pi.add_apply,integral_add (integrable_const _)
      ((F.integrable_power (μ t) B m).const_mul (U^k)),integral_const_mul, integral_const,
      smul_eq_mul] at hh
    rw [mul_left_comm (U^m)] at hh
    exact hh
  have he := Finset.sum_le_sum (s := B) fun t _ => hu t
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul] at he
  apply le_of_mul_le_mul_left _ (pow_pos hU m)
  unfold row mass at *
  linarith only [he,mul_le_mul_of_nonneg_left h (pow_pos hU k).le]

theorem bounded (F : Clock Ω) (μ : Site → Measure Ω) [∀ t, IsFiniteMeasure (μ t)]
    (B : Finset Site) : row F μ B 1 ≤ mass μ B * B.card := by
  rw [row,mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  have h := integral_mono (F.integrable_power (μ t) B 1)
    (integrable_const (B.card:ℝ)) (fun s => by simpa using F.le_card B s)
  rw [integral_const,smul_eq_mul] at h
  exact h

theorem row_bound (g : ∀ t ∈ block o i, Prices ν ρ F (μ t) A (incoming μ) t m n j K Z)
    (r : Ratio ν ρ m n j K C) (hm : 0 < m) (hn : 1 ≤ n) (hZ : 0 ≤ Z)
    (hA : block o i ⊆ A) :
    row F μ (block o i) m ≤ mass μ (block o i) * (C * Z * (duration ν ρ i)^m) := by
  have he := Finset.sum_le_sum (s := block o i) fun t ht => (g _ ht).iterate r hm hn hZ hA
  rw [Finset.sum_const,nsmul_eq_mul,block_card] at he
  rw [← scale_mul]
  unfold row mass
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
