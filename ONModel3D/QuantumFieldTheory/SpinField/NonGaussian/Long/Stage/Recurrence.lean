module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Panel

/-! Sum the shell costs at the actual parent entrances. Only the exponential cone estimate is required in addition to the temporal and geometric comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

variable {d A C ξ : ℝ}

def tailRow (z : Stage Λ) (ℓ j : ℕ) : z.Reading :=
  fun x e q => powers (fun i => z.passRow i x e q) 4 ℓ j

theorem Valid.known_tail (hz : z.Valid) (ℓ j : ℕ) : Known (z.tailRow ℓ j) :=
  fun x e => Finset.measurable_sum (Finset.Ico ℓ (j+1)) fun i _ =>
    (hz.known_pass (j-i-4) x e).const_mul (ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))))

theorem Valid.tail (hz : z.Valid) (ℓ j : ℕ) :
    z.sum (z.tailRow ℓ j) = powers z.P 4 ℓ j := by
  let F (i : ℕ) : z.Reading := fun x e q =>
    ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))) * z.passRow (j-i-4) x e q
  have hf (i) : Known (F i) := (hz.known_pass _).smul _
  exact (sum_fin hf (Finset.Ico ℓ (j+1))).trans
    (Finset.sum_congr rfl fun _ _ => sum_scale (hz.known_pass _) _)

def factor (K δ M ρ V U : ℝ) (u : ℕ) :=
  V * U * (Layer.shiftCost M ρ u * Layer.angular K δ)

theorem factor_pos {K δ : ℝ} (hK : 0 ≤ K) (hd : 0 < δ) (hM : 0 < M) (hV : 0 < V)
    (hU : 0 < U) (ρ : ℝ) (u : ℕ) :
    0 < factor K δ M ρ V U u :=
  mul_pos (mul_pos hV hU) (mul_pos (Layer.shiftCost_pos hM _ _) (Layer.angular_pos hK hd))

structure Setup (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (B u ℓ : ℕ) (c V ρ M U ε d : ℝ) : Prop where
  valid : z.Valid
  shrink : Prediction.Shrink ν B
  rate : Layer.Rate ν ρ M
  power : 0 ≤ ρ
  cost : 0 < M
  fee : 0 ≤ V
  clock : 0 ≤ U
  ready : ∀ x, (z.layer x).Ready c B u ℓ
  fast : Layer.Fast ν ρ U ε z.k z.s.v
  full : z.Full d
  lower : 0 < d

theorem Setup.fine (h : z.Setup ν B u ℓ c V ρ M U ε d) (hν : IsFreeBoundaryState betaChi ν)
    (hj : j ≤ z.k) (hl : ℓ ≤ j) :
    z.P j ≤ z.cone ν V c j ℓ +
      ENNReal.ofReal (markCost (factor z.K z.δ M ρ V U u) ε z.k) * powers z.P 4 ℓ j := by
  rw [cone,add_comm,← h.valid.tail,← sum_scale (h.valid.known_tail _ _),
    ← sum_add ((h.valid.known_tail _ _).smul _)]
  refine sum_le fun x hx e q hq => ?_
  rw [add_comm]
  exact (h.ready x).pay hν h.shrink (h.full.panel x hx q hq).1 h.fee h.power h.cost
    h.rate h.clock h.fast (h.valid.old x e) hj hl e.val.2

def envelope (A d C : ℝ) := max (1/d * (2:ℝ)^(3+C/2)) (A * (2:ℝ)^(C/2))

theorem envelope_pos (A C : ℝ) (hd : 0 < d) : 0 < envelope A d C :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

def Survives (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c A ξ : ℝ)
    (ℓ : ℕ) :=
  ∀ j ≤ z.k, ℓ + 3 < j → z.cone ν V c j ℓ ≤
    ENNReal.ofReal (A * ((2:ℝ)^(ξ * ↑(j-ℓ)) * rootMass (boxSum ν) z.s.v (j-ℓ))) * z.incomingMass

theorem Setup.recurrence (h : z.Setup ν B u ℓ c V ρ M U ε d)
    (hν : IsFreeBoundaryState betaChi ν) (hg : Growth (dyadicLog (boxSum ν)) C)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hcone : z.Survives ν V c A ξ ℓ) :
    ∀ j ≤ z.k, z.P j ≤
      ENNReal.ofReal (envelope A d C * profile (boxSum ν) z.s.v ξ ℓ j) * z.incomingMass +
      ENNReal.ofReal (markCost (factor z.K z.δ M ρ V U u) ε z.k) * powers z.P 4 ℓ j := by
  intro i hi
  have hiv : i ≤ z.s.v := hi.trans (h.valid.layer z.start).le
  have hX := boxSum_pos hν
  have hh := (profile_pos hX z.s.v ξ ℓ i).le
  by_cases hl : i ≤ ℓ + 3
  · refine (h.valid.coarse h.full h.lower i).trans (le_trans ?_ le_self_add)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hb := mul_le_mul_of_nonneg_left (small_le_profile hX hg hξ hiv hl) (one_div_pos.mpr h.lower).le
    rw [mul_one,← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  refine (h.fine hν hi (by omega)).trans (add_le_add ((hcone i hi (by omega)).trans ?_) le_rfl)
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hb := mul_le_mul_of_nonneg_left (cone_le_profile hX hg hξ (show ℓ ≤ i by omega) hiv) hA
  rw [← mul_assoc A ((2:ℝ)^(C/2))] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
