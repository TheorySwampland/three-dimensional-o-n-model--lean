module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
import Mathlib.Tactic.Ring

/-! Read a new finite word from a private reconstruction. The
change of law costs at most the reconstruction loss and twice
the probability of replacing the output by an independent letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory Finset
open Recovery.Letter.Channel (Decoder)
open UniqueCFT.Report (Law)
open Recovery.Letter

variable {X A B : Type} [MeasurableSpace X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {ρ : Measure X} (D : Decoder A X ρ) {k : X → B} (hk : Measurable k)

private theorem pieces {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {K : X → B} (h : Measurable K) :
    (∑ b, ∫ x in K ⁻¹' {b}, f x ∂μ) = ∫ x, f x ∂μ := by
  simpa only [mul_one] using (Decoder.decompose K h hf (fun _ => 1)).2.symm

def prob (k : X → B) (a : A) (b : B) : ℝ :=
  ∫ x in k ⁻¹' {b}, D.weight x ∂ρ.restrict (D.word ⁻¹' {a})

omit [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem prob_nonneg (k : X → B) (a : A) (b : B) : 0 ≤ prob D k a b :=
  integral_nonneg_of_ae ((ae_restrict_of_ae (ae_restrict_of_ae D.positive)).mono
    fun _ hx => hx.le)

omit [MeasurableSingletonClass A] in
include hk in
theorem prob_total (a : A) : ∑ b, prob D k a b = 1 :=
  (pieces D.integrable.integrableOn hk).trans (D.unit a)

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem prob_mean (p : Law A) (k : X → B) (b : B) :
    p.mean (fun a => prob D k a b) = ∫ x in k ⁻¹' {b}, D.fill p.mass x ∂ρ := by
  unfold Law.mean Decoder.fill
  rw [(Decoder.decompose D.word D.measurable
    (D.integrable.integrableOn (s := k ⁻¹' {b})) p.mass).2]
  refine sum_congr rfl fun a _ => ?_
  unfold prob
  rw [mul_comm,Measure.restrict_comm (D.measurable (measurableSet_singleton a))]

def post (e : Tag.Gain) (q : Law B) (a : A) : Law B where
  mass b := (1-e.val) * prob D k a b + e.val * q.mass b
  positive b := add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith only [e.lt]) (prob_nonneg ..)) (mul_pos e.pos (q.positive b))
  total := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,prob_total D hk,q.total]
    ring

omit [MeasurableSingletonClass A] in
theorem post_cost (p : Law A) (e : Tag.Gain) (q : Law B) :
    ∑ b, |(p.bind (post D hk e q)).mass b - p.mean (fun a => prob D k a b)| ≤ 2 * e.val := by
  let u (b : B) := p.mean (fun a => prob D k a b)
  have ht : ∑ b, u b = 1 := by
    unfold u
    rw [← p.mean_sum _ (fun b a => prob D k a b)]
    simp only [prob_total D hk,p.mean_const]
  have he (b : B) : |(p.bind (post D hk e q)).mass b - u b| ≤ e.val * (q.mass b + u b) := by
    have hu : 0 ≤ u b := p.mean_nonneg fun _ => prob_nonneg ..
    rw [show (p.bind (post D hk e q)).mass b - u b = e.val * (q.mass b - u b) by
      simp only [Law.bind_mass,post,p.mean_add,p.mean_const_mul,p.mean_const,u]
      ring,abs_mul,abs_of_pos e.pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans_eq (by
      rw [abs_of_pos (q.positive b),abs_of_nonneg hu])) e.pos.le
  refine (sum_le_sum fun b _ => he b).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,q.total,ht,one_add_one_eq_two,mul_comm]

theorem post_bound (p : Law A) (e : Tag.Gain) (q y : Law B) {f : X → ℝ}
    (hf : Integrable f ρ) (hy : ∀ b, y.mass b = ∫ x in k ⁻¹' {b}, f x ∂ρ) :
    ∑ b, |(p.bind (post D hk e q)).mass b - y.mass b| ≤
      2 * e.val + ∫ x, |D.fill p.mass x - f x| ∂ρ := by
  refine (sum_le_sum fun b _ => abs_sub_le _ (p.mean fun a => prob D k a b) _).trans ?_
  rw [sum_add_distrib,← pieces ((D.fill_integrable p.mass).sub hf).abs (f := fun x => |D.fill p.mass x - f x|) hk]
  refine add_le_add (post_cost D hk p e q) (sum_le_sum fun b _ => ?_)
  rw [prob_mean,hy,← integral_sub (D.fill_integrable p.mass).integrableOn hf.integrableOn]
  exact abs_integral_le_integral_abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
