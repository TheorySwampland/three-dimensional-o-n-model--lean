module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Exposure

/-! Split each fine screen into the cone survival term and the costs of recounting candidate endpoints. The guard on the delay is uniform across the interval. -/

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

def toll (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ V : ℝ) (v j i : ℕ) :=
  ENNReal.ofReal (fee ν ρ V v (j-i))

theorem pay_end (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (q : ↥Λ → ℝ) (a d : ↥Λ) :
    (∑' w, p.flag Subtype.val j ω d.val w * ordinary G q a d w) ≤
      (if p.near 0 d.val then Marked.total G q a d (p.damping ν V c j ℓ ω d) else 0) +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        (∑' w, p.flag Subtype.val j ω d.val w *
          Marked.read G q a d (p.marked ν ρ c (j-i) ω d) w) := by
  refine (tsum_le_tsum fun w => pay_flag hν hV ρ c hf ℓ ω q a d w).trans_eq ?_
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  congr 1
  · by_cases h : p.near 0 d.val <;> simp [h,Marked.total]
  simp only [toll,ENNReal.tsum_mul_left]

theorem pay_test (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (q : ↥Λ → ℝ) (a : ↥Λ) :
    p.test q a j ω 1 ≤ p.survival ν V c j ℓ q a ω +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        p.test q a j ω (p.marked ν ρ c (j-i) ω) := by
  rw [test_one]
  refine (Finset.sum_le_sum fun d _ => pay_end hν hV ρ c hf ℓ ω q a d).trans_eq ?_
  rw [Finset.sum_add_distrib,survival,localEnds,Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]
  simp only [test,Finset.mul_sum]

structure Ready (p : Layer) (c : ℝ) (B u ℓ : ℕ) : Prop where
  valid : p.Valid
  small : c ≤ 1
  pos : 0 < c
  drift : 3100*p.drift ≤ c/16
  gap : 120 ≤ c * (2:ℝ)^ℓ
  layer : 100*(p.K+6) ≤ (2:ℝ)^ℓ
  available : u ≤ p.s.u
  width : 16*(B:ℝ) ≤ c*2^u
  delay : 0 < ℓ

theorem Ready.safe {i : ℕ} (h : p.Ready c B u ℓ) (hj : j ≤ p.k)
    (hi : i ∈ Finset.Ico ℓ (j+1)) :
    p.fine j ∧ j-i < j ∧ p.Protected c B u (j-i) j := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
  have he := h.valid.length
  have hm := h.delay
  refine ⟨p.fine_of_gap h.layer (by omega),by omega,
    h.valid,h.small,h.pos,h.drift,hj,h.valid.gap hj (Nat.sub_le _ _) ?_,?_,h.width⟩
  · exact h.gap.trans (mul_le_mul_of_nonneg_left (dyadic_le (by omega)) h.pos.le)
  exact h.available.trans (by unfold index; omega)

theorem Ready.pointwise (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hV : 0 ≤ V) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : Rate ν ρ M)
    (hj : j ≤ p.k) (hl : ℓ ≤ j) (ω : Table) (a : ↥Λ) :
    p.test q a j ω 1 ≤ p.survival ν V c j ℓ q a ω +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        (ENNReal.ofReal (shiftCost M ρ u / p.size (j-i)^3) * p.recount q a j (j-i) ω) := by
  refine (pay_test hν hV ρ c (p.fine_of_gap h.layer hl) ℓ ω q a).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_))
  obtain ⟨hf,_,hg⟩ := h.safe hj hi
  exact mul_le_mul_right (hg.count hν hB hq hf hρ hM hrate ω a) _

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
