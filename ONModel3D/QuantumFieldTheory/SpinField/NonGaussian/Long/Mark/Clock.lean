module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recursion

/-! The physical shell time uses the magnetic mass ratio at the current parent. A dyadic envelope suffices for changing the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

open Bridge Bridge.Prediction Threshold
open Relative (points duration duration_pos)
open Relative.Probe (frame points_in lifted_points)
open NearLeg (width width_pos)
open Local (corner mem_block tile_near)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℕ}
    {Λ : Finset Site} {q r : ↥Λ → ℝ} {a d g : ↥Λ} {ρ M : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Qualification (amplitude_pos)
variable {ℓ : ℕ} {V U ε : ℝ} {W : Table → ℝ≥0∞}

def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (v t : ℕ) :=
  ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v) * boxSum ν (2^(v-t)) / boxSum ν (2^v)

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (v t : ℕ) : 0 < unit ν v t :=
  div_pos (mul_pos (mul_pos (by positivity) (amplitude_pos hν _)) (boxSum_pos hν _)) (boxSum_pos hν _)

def fee (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ V : ℝ) (v t : ℕ) :=
  V * duration ν ρ (v-t) / unit ν v t

theorem fee_nonneg (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ : ℝ) (v t : ℕ) :
    0 ≤ fee ν ρ V v t :=
  div_nonneg (mul_nonneg hV (duration_pos hν _ _).le) (unit_pos hν _ _).le

def Fast (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ U ε : ℝ) (k v : ℕ) :=
  ∀ t ≤ k, duration ν ρ (v-t) ≤ U * (2:ℝ)^(ε*k) * unit ν v t

theorem fast_of_wick {F : Critical.Spacing → SpinConfiguration 2 → Field 2} {σ C : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hσ : 3/2 < σ) (hσ' : σ < 3) (hC : 0 < C) (he : 0 < ε) :
    ∃ ρ : ℝ, σ < ρ ∧ ρ < 3 ∧ ∃ U : ℝ, 0 < U ∧ ∀ k : ℕ, ∀ᶠ v : ℕ in atTop,
      Charge.Regular (Qualification.amplitude ν) (-σ) C (2^v) → Fast ν ρ U ε k v := by
  obtain ⟨r,hr,hr',A,hA,h⟩ := Outward.time_bound hν hF hW hσ hσ' hC he
  refine ⟨r,hr,hr',A,hA,fun k => ?_⟩
  filter_upwards [h k,eventually_ge_atTop k] with v hv hkv hreg t ht
  have hm : duration ν r (v-t) ≤ Range.time (Qualification.amplitude ν) r (2^(v-t)) := by
    rw [duration,Range.time,Nat.cast_pow,Nat.cast_two]
    exact mul_le_mul_of_nonneg_left (Range.dyadicWeight_le_weight ..) (by positivity)
  refine hm.trans ((hv hreg t ht (ht.trans hkv)).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) he.le)) hA.le) (unit_pos hν _ _).le

theorem ratio_eq (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j) :
    p.size j / p.size (j-t) = (2:ℝ)^(-(t:ℝ)) := by
  rw [ratio (Nat.sub_le j t) (hj.trans hp.le),Nat.sub_sub_self ht,
    Real.rpow_neg (by norm_num),Real.rpow_natCast]
  have hs := p.size_pos j
  field_simp

theorem Fast.cost (hs : Fast ν ρ U ε p.k p.s.v)
    (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j) (hν : IsFreeBoundaryState betaChi ν)
    (hM : 0 < M) (hV : 0 ≤ V) (u : ℕ) :
    fee ν ρ V p.s.v (j-t) *
        (p.coefficient M ρ u * (p.k:ℝ)^2 * (p.size j / p.size (j-t))) ≤
      markCost (V * U * p.coefficient M ρ u) ε p.k * (2:ℝ)^(-(t:ℝ)) := by
  rw [ratio_eq hp hj ht,fee,markCost]
  have hm := hp.coefficient_pos hM ρ u
  have hu := unit_pos hν p.s.v (j-t)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs _ ((Nat.sub_le j t).trans hj)) hV) hu.le)
    (by positivity)).trans_eq ?_
  field_simp

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
