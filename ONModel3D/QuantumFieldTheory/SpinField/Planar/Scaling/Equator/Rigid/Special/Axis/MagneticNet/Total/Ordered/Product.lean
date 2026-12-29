module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Translated time-zero products belong to (L^2), also at coincident
times. Their symmetric cutoffs can be removed in pairings with (L^2)
test vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
open NonGaussian.Charge.Truncation (clip continuous_clip clip_eq abs_clip_le)

private theorem product_memLp_of_square {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {f : ℕ → I → Ω → ℝ} {g : I → Ω → ℝ} {R : ℝ}
    (hm : ∀ n i, AEStronglyMeasurable (f n i) μ)
    (h : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i))
    (hb : ∀ n, Integrable (fun w => (∏ i, f n i w)^2) μ ∧
      (∫ w, (∏ i, f n i w)^2 ∂μ) ≤ R) :
    MemLp (fun w => ∏ i, g i w) 2 μ := by
  let F (n : ℕ) (w : Ω) := ∏ i, f n i w
  let G (w : Ω) := ∏ i, g i w
  let D := ENNReal.ofReal (R ^ ((2:ℝ)⁻¹))
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have he : F n = ∏ i, f n i := funext fun w => (Finset.prod_apply w _ _).symm
    rw [he]
    exact Finset.aestronglyMeasurable_prod _ fun i _ => hm n i
  have h₂ (n : ℕ) : MemLp (F n) 2 μ := (memLp_two_iff_integrable_sq (hF n)).mpr (hb n).1
  have hD (n : ℕ) : eLpNorm (F n) 2 μ ≤ D := by
    rw [(h₂ n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun w => sq_nonneg (F n w))
      (hb n).2 (by positivity : 0 ≤ (2:ℝ)⁻¹))
  obtain ⟨b,_,ha⟩ := Margin.PlaneWord.extract h (univ : Finset I)
  have ha' : ∀ᵐ w ∂μ, Tendsto (fun n => F (b n) w) atTop (𝓝 (G w)) := by
    filter_upwards [ha] with w hw
    exact tendsto_finsetProd _ fun i hi => hw i hi
  have hG := aestronglyMeasurable_of_tendsto_ae atTop (fun n => hF (b n)) ha'
  exact (Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n => hD (b n))
    (fun n => hF (b n)) hG ha').trans_lt ENNReal.ofReal_lt_top

theorem weighted_product_clip_limit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {g : I → Ω → ℝ} {u : Ω → ℂ}
    (hu : MemLp u 2 μ) (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hG : MemLp (fun w => ∏ i, g i w) 2 μ) :
    Tendsto (fun c : ℝ => ∫ w, conj (u w) * ((∏ i, clip c (g i w) : ℝ) : ℂ) ∂μ)
      atTop (𝓝 (∫ w, conj (u w) * ((∏ i, g i w : ℝ) : ℂ) ∂μ)) := by
  let G (w : Ω) := ∏ i, g i w
  have hdom : Integrable (fun w => ‖u w‖ * ‖G w‖) μ := hu.norm.integrable_mul hG.norm
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖u w‖ * ‖G w‖)
    (.of_forall fun c => ?_) ?_ hdom ?_
  · have hmeas : AEStronglyMeasurable (fun w => ∏ i, clip c (g i w)) μ := by
      rw [show (fun w => ∏ i, clip c (g i w)) = ∏ i, (fun w => clip c (g i w)) from
        funext fun w => (Finset.prod_apply w univ (fun i x => clip c (g i x))).symm]
      exact Finset.aestronglyMeasurable_prod _ fun i _ =>
        (continuous_clip c).comp_aestronglyMeasurable (hm i)
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
    refine .of_forall fun w => ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [G, norm_prod, Real.norm_eq_abs]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le hc _
  · refine .of_forall fun w => ?_
    have h : Tendsto (fun c : ℝ => ∏ i, clip c (g i w)) atTop (𝓝 (G w)) := by
      refine tendsto_finsetProd _ fun i _ => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |g i w|] with c hc
      exact (clip_eq hc).symm
    exact ((Complex.continuous_ofReal.tendsto _).comp h).const_mul _

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Probe (Letter Traces)
open Selection.Letter.Packet.Field.Annulus (move)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))

include hν hS ha hl hp hQ hq h₂ hy hd

theorem product_memLp (T : Traces hm) {k : ℕ} (b : Fin k → Letter) (s : Fin k → ℝ) :
    MemLp (fun w => ∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w)) 2 Q.toMeasure := by
  let l (i : Fin k) := (b i).color
  obtain ⟨R,hR⟩ := PlaneWord.placed_square_bound hν hS ha hl hp hQ hm hq h₂ hy hd l s
    (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) (fun i => (b i).plane_nonneg)
  exact product_memLp_of_square (fun n i => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => PlaneWord.placed_inMeasure hν hS ha hl hm (l i) (s i)
      (T.limit (b i).color (b i).level (b i).point.2)
      (T.real (b i).color (b i).level (b i).point.2)) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
