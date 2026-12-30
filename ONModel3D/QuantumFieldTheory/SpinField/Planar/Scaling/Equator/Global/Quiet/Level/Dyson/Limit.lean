module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Evolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convergence of angular evolutions when all their initial words
converge. Subtract a multiple of the weight from the error and retain
the positive part. The integral equation halves the required multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson.Evolution

open Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w v : Word → H} {F G : ℝ → Word → H} {c r B : ℝ} {l : Word}

private def remainder (c B : ℝ) (F G : ℝ → Word → H) (r : ℝ) (l : Word) :=
  max (‖F r l - G r l‖ - B * weight c r l) 0

private theorem remainder_le (hf : Evolution c w F) (hg : Evolution c v G)
    (hB : 0 ≤ B) (hr : Valid r l) : remainder c B F G r l ≤ 4 * weight c r l := by
  have hp := weight_nonneg hf.nonneg r l
  refine max_le ?_ (by positivity)
  exact (sub_le_self _ (mul_nonneg hB hp)).trans ((norm_sub_le _ _).trans
    ((add_le_add (hf.norm_le hr) (hg.norm_le hr)).trans_eq (by ring)))

private theorem remainder_int (hf : Evolution c w F) (hg : Evolution c v G) (B : ℝ)
    (hr : Valid r l) :
    IntegrableOn (fun t => remainder c B F G t ((t,())::l)) (Ioo 0 r) :=
  ((((hf.integrable hr).sub (hg.integrable hr)).norm).sub
    ((weight_integrable c r l).const_mul B)).sup (integrable_const 0)

private theorem remainder_step (hf : Evolution c w F) (hg : Evolution c v G) (hB : 0 ≤ B)
    (hr : Valid r l) :
    remainder c (B/2) F G r l ≤
      ‖w l - v l‖ + ∫ t in Ioo 0 r, remainder c B F G t ((t,())::l) := by
  let R := fun t => remainder c B F G t ((t,())::l)
  let L := fun t => B * weight c t ((t,())::l)
  have hi := remainder_int hf hg B hr
  have hj := (weight_integrable c r l).const_mul B
  have hk : (∫ t in Ioo 0 r, L t) ≤ B/2 * weight c r l := by
    dsimp only [L]
    rw [integral_const_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (integral_weight hf.nonneg hr.radius.1 l) hB
  have hm : ‖F r l - G r l‖ ≤ ‖w l - v l‖ + ∫ t in Ioo 0 r, R t + L t := by
    rw [hf.eq hr,hg.eq hr,add_sub_add_comm,← integral_sub (hf.integrable hr) (hg.integrable hr)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hf.integrable hr).sub (hg.integrable hr)).norm (hi.add hj) ?_)
    exact .of_forall fun t => sub_le_iff_le_add.mp (le_max_left _ _)
  have hn : 0 ≤ ∫ t in Ioo 0 r, R t := integral_nonneg (fun _ => le_max_right _ _)
  have he : (∫ t in Ioo 0 r, R t + L t) =
      (∫ t in Ioo 0 r, R t) + ∫ t in Ioo 0 r, L t := integral_add hi hj
  rw [he] at hm
  refine max_le ?_ (add_nonneg (norm_nonneg _) hn)
  change _ ≤ _ + ∫ t in Ioo 0 r, R t
  linarith only [hm,hk]

variable {W : ℕ → Word → H} {Y : ℕ → ℝ → Word → H}

private theorem remainder_tendsto (hf : ∀ n, Evolution c (W n) (Y n)) (hg : Evolution c v G)
    (hw : ∀ {r l}, Valid r l → Tendsto (fun n => W n l) atTop (𝓝 (v l)))
    (k : ℕ) : ∀ {r l}, Valid r l →
      Tendsto (fun n => remainder c (4*(1/2)^k) (Y n) G r l) atTop (𝓝 0) := by
  induction k with
  | zero =>
    intro r l hr
    have he (n : ℕ) : remainder c (4*(1/2)^0) (Y n) G r l = 0 := by
      rw [remainder,pow_zero,mul_one,max_eq_right]
      exact sub_nonpos.mpr ((norm_sub_le _ _).trans
        ((add_le_add ((hf n).norm_le hr) (hg.norm_le hr)).trans_eq (by ring)))
    exact tendsto_const_nhds.congr fun n => (he n).symm
  | succ k ih =>
    intro r l hr
    let B : ℝ := 4*(1/2)^k
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have ht : Tendsto
        (fun n => ∫ t in Ioo 0 r, remainder c B (Y n) G t ((t,())::l)) atTop (𝓝 0) := by
      rw [show (𝓝 (0:ℝ)) = 𝓝 (∫ _ in Ioo 0 r, (0:ℝ)) by rw [integral_zero]]
      refine tendsto_integral_of_dominated_convergence
        (fun t => 4 * weight c t ((t,())::l))
        (fun n => (remainder_int (hf n) hg B hr).aestronglyMeasurable)
        ((weight_integrable c r l).const_mul 4) ?_ ?_
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg (show 0 ≤ remainder c B (Y n) G t ((t,())::l) from le_max_right _ _)]
        exact remainder_le (hf n) hg hB (hr.cons ht)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ih (hr.cons ht)
    have ha := (((hw hr).sub (tendsto_const_nhds (x := v l))).norm).add ht
    rw [sub_self,norm_zero,zero_add] at ha
    rw [show 4*(1/2:ℝ)^(k+1) = B/2 by dsimp only [B]; rw [pow_succ]; ring]
    exact squeeze_zero (fun _ => le_max_right _ _) (fun n => remainder_step (hf n) hg hB hr) ha

/-- Bounded angular evolutions converge on every ordered word. -/
theorem tendsto (hf : ∀ n, Evolution c (W n) (Y n)) (hg : Evolution c v G)
    (hw : ∀ {r l}, Valid r l → Tendsto (fun n => W n l) atTop (𝓝 (v l)))
    (hr : Valid r l) : Tendsto (fun n => Y n r l) atTop (𝓝 (G r l)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := (ht.const_mul 4).mul_const (weight c r l)
  rw [mul_zero,zero_mul] at hu
  obtain ⟨k,hk⟩ := (hu.eventually_lt_const (half_pos hε)).exists
  filter_upwards [(remainder_tendsto hf hg hw k hr).eventually_lt_const (half_pos hε)] with n hn
  rw [dist_eq_norm]
  have h := (le_max_left _ _).trans_lt (show remainder c _ (Y n) G r l < ε/2 from hn)
  linarith only [h,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson.Evolution
