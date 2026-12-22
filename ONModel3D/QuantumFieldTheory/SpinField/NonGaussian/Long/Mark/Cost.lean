module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Screen

/-! At a fixed residual graph the first moment terms are paid from earlier screens. The entrance history can have any measurable nonnegative weight fixed by the new wave refreshes. -/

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

def tested (p : Layer) (W : Table → ℝ≥0∞) (q : ↥Λ → ℝ) (a : ↥Λ) (j : ℕ) :=
  ∫⁻ ω, W ω * p.test q a j ω 1 ∂law

def escaped (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ) (j ℓ : ℕ)
    (W : Table → ℝ≥0∞) (q : ↥Λ → ℝ) (a : ↥Λ) :=
  ∫⁻ ω, W ω * p.survival ν V c j ℓ q a ω ∂law

def Old (p : Layer) (W : Table → ℝ≥0∞) :=
  Measurable W ∧ ∀ h < p.k, ∀ ω v, W (p.replace h ω v) = W ω

def payment (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ V M : ℝ)
    (u j i : ℕ) (q : ↥Λ → ℝ) (a : ↥Λ) (ω : Table) :=
  toll ν ρ V p.s.v j i *
    (ENNReal.ofReal (shiftCost M ρ u / p.size (j-i)^3) * p.recount q a j (j-i) ω)

theorem measurable_payment (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ V M : ℝ) (u j i : ℕ) (q : ↥Λ → ℝ) (a : ↥Λ) :
    Measurable (p.payment ν ρ V M u j i q a) :=
  ((p.measurable_recount q a j (j-i)).const_mul _).const_mul _

theorem Ready.pay_one {i : ℕ} (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hU : 0 ≤ U) (hw : p.Old W)
    (hV : 0 ≤ V) (hM : 0 < M) (hs : Fast ν ρ U ε p.k p.s.v)
    (hj : j ≤ p.k) (hi : i ∈ Finset.Ico ℓ (j+1)) (q : ↥Λ → ℝ) (a : ↥Λ) :
    (∫⁻ ω, W ω * p.payment ν ρ V M u j i q a ω ∂law) ≤
      ENNReal.ofReal (markCost (V * U * p.coefficient M ρ u) ε p.k) *
        (ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))) * p.tested W q a (j-i-4)) := by
  obtain ⟨hf,ht,_⟩ := h.safe hj hi
  have hc := h.valid.recount_le ht hj hf hw.1
    (hw.2 _ ((Nat.sub_le _ _).trans_lt (ht.trans_le hj))) q a
  simp only [payment,toll,mul_left_comm (W _) (ENNReal.ofReal _) _,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right hc _) _).trans ?_
  rw [← mul_assoc _ (p.charge ..),cost_eq p hM,← mul_assoc,
    ← ENNReal.ofReal_mul (fee_nonneg hν hV ..),← mul_assoc (ENNReal.ofReal (markCost ..)),
    ← ENNReal.ofReal_mul (markCost_nonneg (mul_nonneg (mul_nonneg hV hU)
      (h.valid.coefficient_pos hM ρ u).le) ..)]
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hs.cost h.valid hj (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2) hν hM hV u)) _

theorem Ready.pay (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hV : 0 ≤ V) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : Rate ν ρ M)
    (hU : 0 ≤ U) (hs : Fast ν ρ U ε p.k p.s.v) (hw : p.Old W) (hj : j ≤ p.k) (hl : ℓ ≤ j) (a : ↥Λ) :
    p.tested W q a j ≤ p.escaped ν V c j ℓ W q a +
      ENNReal.ofReal (markCost (V * U * p.coefficient M ρ u) ε p.k) *
        powers (p.tested W q a) 4 ℓ j := by
  have hm (i) : Measurable fun ω => W ω * p.payment ν ρ V M u j i q a ω := hw.1.mul (p.measurable_payment ν ρ V M u j i q a)
  refine le_trans (lintegral_mono (g := fun ω => W ω * p.survival ν V c j ℓ q a ω +
    ∑ i ∈ Finset.Ico ℓ (j+1), W ω * p.payment ν ρ V M u j i q a ω)
    (μ := law) fun ω => ?_) ?_
  · dsimp only
    rw [← Finset.mul_sum,← mul_add]
    exact mul_le_mul_right (h.pointwise hν hB hq hV hρ hM hrate hj hl ω a) _
  have hadd : Measurable fun ω => ∑ i ∈ Finset.Ico ℓ (j+1), W ω * p.payment ν ρ V M u j i q a ω :=
    Finset.measurable_sum _ fun i _ => hm i
  rw [lintegral_add_right _ hadd,
    lintegral_finsetSum _ (f := fun i ω => W ω * p.payment ν ρ V M u j i q a ω) (fun i _ => hm i),powers,Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ hi => h.pay_one hν hU hw hV hM hs hj hi q a)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
