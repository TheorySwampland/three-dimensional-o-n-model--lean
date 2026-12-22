module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Mass

/-! Sum over replacement bridges before refreshing the wave. The old table weight and the coarse screen are each retained to the first power. -/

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

variable {W : Table → ℝ≥0∞}

theorem measurable_counts (p : Layer) (Λ : Finset Site) (j t : ℕ) (y : Site) (w : List ↥Λ) :
    Measurable fun ω => p.counts Λ j t ω y w :=
  Finset.measurable_sum _ fun d _ => p.flag_measurable Subtype.val j d.val w

theorem measurable_recount (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j t : ℕ) :
    Measurable (p.recount q a j t) :=
  Finset.measurable_sum _ fun z _ => Measurable.tsum fun w =>
    (p.measurable_counts Λ j t z.val w).mul_const _

theorem measurable_test_one (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j : ℕ) :
    Measurable fun ω => p.test q a j ω 1 := by
  simp only [test_one]
  exact Finset.measurable_sum _ fun z _ => Measurable.tsum fun w =>
    (p.flag_measurable Subtype.val j z.val w).mul_const _

theorem weigh {f : ↥Λ → List ↥Λ → Table → ℝ≥0∞} (hw : Measurable W)
    (hm : ∀ d w, Measurable (f d w)) (T : Finset ↥Λ) (q : ↥Λ → ℝ) (a : ↥Λ) :
    (∫⁻ ω, W ω * (∑ d ∈ T, ∑' w, f d w ω * ordinary G q a d w) ∂law) =
      total law T (ordinary G q a) (fun d w ω => W ω * f d w ω) := by
  rw [total_eq_lintegral (W := fun d w ω => W ω * f d w ω) (fun d _ w => hw.mul (hm d w))]
  simp only [Finset.mul_sum,ENNReal.tsum_mul_left,mul_assoc]

theorem Valid.recount_le (hp : p.Valid)
    (ht : t < j) (hj : j ≤ p.k) (hf : p.fine j)
    (hw : Measurable W) (hu : ∀ ω c, W (p.replace (t-4) ω c) = W ω)
    (q : ↥Λ → ℝ) (a : ↥Λ) :
    (∫⁻ ω, W ω * p.recount q a j t ω ∂law) ≤
      p.charge j t * ∫⁻ ω, W ω * p.test q a (t-4) ω 1 ∂law := by
  simp only [recount,test_one]
  rw [weigh (f := fun z v ω => p.counts Λ j t ω z.val v)
    hw (fun z v => p.measurable_counts Λ j t z.val v),
    weigh (f := fun z v ω => p.flag Subtype.val (t-4) ω z.val v)
    hw (fun z v => p.flag_measurable _ _ _ v),
    ← total_const_mul (p.charge_ne_top j t)]
  refine Finset.sum_le_sum fun z _ => tsum_le_tsum fun v => mul_le_mul_left ?_ _
  rw [lintegral_const_mul' _ _ (p.charge_ne_top j t)]
  exact hp.average ht hj hf v (fun _ h => (in_close.mp h).2) hw hu

def coefficient (p : Layer) (M ρ : ℝ) (u : ℕ) := shiftCost M ρ u * angular p.K p.δ

theorem Valid.coefficient_pos (hp : p.Valid) (hM : 0 < M) (ρ : ℝ) (u : ℕ) :
    0 < p.coefficient M ρ u :=
  mul_pos (shiftCost_pos hM _ _) (angular_pos ((by norm_num : (0:ℝ) ≤ 8).trans hp.large) hp.positive)

theorem cost_eq (p : Layer) (hM : 0 < M) (ρ : ℝ) (u j t : ℕ) :
    ENNReal.ofReal (shiftCost M ρ u / p.size t^3) * p.charge j t =
      ENNReal.ofReal (p.coefficient M ρ u * (p.k:ℝ)^2 * (p.size j / p.size t)) := by
  have hs := p.size_pos t
  have hr := p.size_pos j
  have hm := shiftCost_pos hM ρ u
  rw [charge,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold coefficient
  field_simp

theorem Protected.average (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hf : p.fine j) (ht : t < j) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : Rate ν ρ M)
    (hw : Measurable W) (hu : ∀ ω v, W (p.replace (t-4) ω v) = W ω) (a : ↥Λ) :
    (∫⁻ ω, W ω * p.test q a j ω (p.marked ν ρ c t ω) ∂law) ≤
      ENNReal.ofReal (p.coefficient M ρ u * (p.k:ℝ)^2 * (p.size j / p.size t)) *
        ∫⁻ ω, W ω * p.test q a (t-4) ω 1 ∂law := by
  rw [← cost_eq p hM ρ u j t,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (h.valid.recount_le ht h.depth hf hw hu q a) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => (mul_le_mul_right
    (h.count hν hB hq hf hρ hM hrate ω a) _).trans_eq (mul_left_comm ..)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
