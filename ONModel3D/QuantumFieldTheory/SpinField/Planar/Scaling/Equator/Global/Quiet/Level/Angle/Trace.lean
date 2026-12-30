module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Cross

/-! A time-zero trace after a positive heat. The cut-off multipliers are
uniformly bounded behind the heat, their squares increase with the cutoff,
and so they converge strongly to one bounded operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Equator.Loop.Time
open NonGaussian.Charge.Truncation (clip)
open scoped Topology InnerProductSpace

section Clip

theorem clip_square {c d x : ℝ} (hc : 0 < c) (hd : c ≤ d) :
    (clip d x - clip c x)^2 + (clip c x)^2 ≤ (clip d x)^2 := by
  have h : 0 ≤ clip c x * (clip d x - clip c x) := by
    unfold NonGaussian.Charge.Truncation.clip
    rcases le_total 0 x with hx | hx
    · have h₁ : max (-c) (min c x) = min c x := max_eq_right ((neg_nonpos.mpr hc.le).trans (le_min hc.le hx))
      have h₂ : max (-d) (min d x) = min d x :=
        max_eq_right ((neg_nonpos.mpr (hc.le.trans hd)).trans (le_min (hc.le.trans hd) hx))
      rw [h₁,h₂]
      exact mul_nonneg (le_min hc.le hx) (sub_nonneg.mpr (min_le_min_right x hd))
    · have h₁ : min c x = x := min_eq_right (hx.trans hc.le)
      have h₂ : min d x = x := min_eq_right (hx.trans (hc.le.trans hd))
      rw [h₁,h₂]
      exact mul_nonneg_of_nonpos_of_nonpos (max_le (neg_nonpos.mpr hc.le) hx)
        (sub_nonpos.mpr (max_le_max_right x (neg_le_neg hd)))
  nlinarith only [h]

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M} (b : Mark hm)

theorem plane_norm_sq (y : space Q) : ‖y‖^2 = ∫ w, ‖y.val w‖^2 ∂Q.toMeasure := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y.val
  rw [L2.inner_def] at h
  have he : (fun w => ⟪y.val w,y.val w⟫_ℂ) = fun w => ((‖y.val w‖^2 : ℝ) : ℂ) := by
    funext w
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [he] at h
  have h' := integral_ofReal (𝕜 := ℂ) (μ := Q.toMeasure) (f := fun w => ‖y.val w‖^2)
  have h₂ := h.symm.trans h'
  exact Complex.ofReal_injective (by push_cast; exact h₂)

theorem plane_sq_integrable (y : space Q) : Integrable (fun w => ‖y.val w‖^2) Q.toMeasure :=
  (Lp.memLp y.val).integrable_norm_pow (by norm_num)

theorem op_increase {c d : ℝ} (hc : 0 < c) (hd : c ≤ d) (y : space Q) :
    ‖b.op (hc.trans_le hd) y - b.op hc y‖^2 + ‖b.op hc y‖^2 ≤ ‖b.op (hc.trans_le hd) y‖^2 := by
  rw [plane_norm_sq,plane_norm_sq,plane_norm_sq,← integral_add (plane_sq_integrable _) (plane_sq_integrable _)]
  refine integral_mono_ae ((plane_sq_integrable _).add (plane_sq_integrable _)) (plane_sq_integrable _) ?_
  filter_upwards [(trim Q b.measurable (hc.trans_le hd)).multiplier_apply y,
    (trim Q b.measurable hc).multiplier_apply y,
    Lp.coeFn_sub (b.op (hc.trans_le hd) y).val (b.op hc y).val] with w h₁ h₂ h₃
  change ‖((b.op (hc.trans_le hd) y).val - (b.op hc y).val) w‖^2 + _ ≤ _
  rw [h₃,Pi.sub_apply]
  change (b.op (hc.trans_le hd) y).val w = ((clip d (b.read w) : ℝ) : ℂ) * y.val w at h₁
  change (b.op hc y).val w = ((clip c (b.read w) : ℝ) : ℂ) * y.val w at h₂
  rw [h₁,h₂,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,sq_abs,← add_mul]
  exact mul_le_mul_of_nonneg_right (clip_square hc hd) (sq_nonneg _)

/-- Bounded cut-off traces of one vector converge. -/
theorem op_converges {y : space Q} {R : ℝ} (hR : ∀ n : ℕ, ‖b.op (level_pos n) y‖ ≤ R) :
    ∃ v, Tendsto (fun n => b.op (level_pos n) y) atTop (𝓝 v) := by
  let g (n : ℕ) := ‖b.op (level_pos n) y‖^2
  have hle {m n : ℕ} (h : m ≤ n) : ((m:ℝ)+1) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
  have hs {m n : ℕ} (h : m ≤ n) :
      ‖b.op (level_pos n) y - b.op (level_pos m) y‖^2 ≤ g n - g m := by
    have := op_increase b (level_pos m) (hle h) y
    exact le_sub_iff_add_le.mpr this
  have hmono : Monotone g := fun m n h => sub_nonneg.mp ((sq_nonneg _).trans (hs h))
  have hb : BddAbove (Set.range g) := ⟨R^2,by
    rintro _ ⟨n,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hR n) 2⟩
  have hc := (tendsto_atTop_ciSup hmono hb).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc (ε^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h := (hs hn).trans_lt ((le_abs_self _).trans_lt (hN n hn))
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h

end Clip

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (b : Mark hm)

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ in
/-- The cut-off traces are uniformly bounded behind a positive heat. -/
theorem op_heat_bound {s : ℝ} (hs : 0 < s) (n : ℕ) (x : space Q) :
    ‖b.op (level_pos n) (C (s*Complex.I) x)‖ ≤ Real.sqrt (rate Q b.plane s) * ‖x‖ := by
  have hc := level_pos n
  let B : Sequence.Reading Q zeroRecord :=
    { value := fun w => (clip ((n:ℝ)+1) (b.read w))^2
      measurable := (((NonGaussian.Charge.Truncation.continuous_clip _).pow 2).measurable.comp
        b.measurable).aestronglyMeasurable
      bounded := ⟨((n:ℝ)+1)^2,.of_forall fun w => by
        rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (NonGaussian.Charge.Truncation.abs_clip hc.le _) 2⟩ }
  have hR := rate_nonneg hν hS hp hQ (ψ := b.plane) (fun x => b.spatial_nonneg _) hs
  have hb := absolute_moments hν hS ha hl hp hQ (ψ := b.plane) (fun x => b.spatial_nonneg _) hs hm
    (swap_smooth b.spatial_smooth) (swap_compact b.spatial_compact) b.limit b.real
    (B := fun x => (clip ((n:ℝ)+1) x)^2) (L := 1) (K := ((n:ℝ)+1)^2)
    ((NonGaussian.Charge.Truncation.continuous_clip _).pow 2)
    (fun x => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (NonGaussian.Charge.Truncation.abs_clip hc.le _) 2)
    zero_le_one (fun x => by
      rw [abs_of_nonneg (sq_nonneg _),one_mul,← sq_abs,← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (NonGaussian.Charge.Truncation.abs_clip_le hc.le _) 2)
  rw [one_mul] at hb
  have hs' := Transfer.plane_sandwich_norm r hν hS ha hl hn hu hv ht he hs hR B hb
  let T := translation hν hS ha hl (Pi.single 0 s)
  have hC : C (s*Complex.I) = T := clock_heat r hν hS ha hl hn hu hv ht he hs
  have hself : star (C (s*Complex.I)) = C (s*Complex.I) := by
    rw [← (H).adjoint (by simpa using hs.le)]
    simp
  have hsq : b.op hc * b.op hc = B.multiplier := by
    refine ContinuousLinearMap.ext fun y => Subtype.ext (Lp.ext ?_)
    filter_upwards [(trim Q b.measurable hc).multiplier_apply (b.op hc y),
      (trim Q b.measurable hc).multiplier_apply y,B.multiplier_apply y] with w h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ h₃.symm)
    rw [show (b.op hc y).val w = _ from h₂]
    change ((clip _ (b.read w) : ℝ) : ℂ) * (((clip _ (b.read w) : ℝ) : ℂ) * _) =
      (((clip _ (b.read w))^2 : ℝ) : ℂ) * _
    push_cast
    ring
  have hq : ‖b.op hc (C (s*Complex.I) x)‖^2 ≤ rate Q b.plane s * ‖x‖^2 := by
    have hi : ⟪b.op hc (C (s*Complex.I) x),b.op hc (C (s*Complex.I) x)⟫_ℂ =
        ⟪x,(T * B.multiplier * T) x⟫_ℂ := by
      rw [← hsq,← hC]
      have h₁ := ContinuousLinearMap.adjoint_inner_right (b.op hc) (C (s*Complex.I) x)
        (b.op hc (C (s*Complex.I) x))
      rw [← h₁,show (b.op hc).adjoint = b.op hc from (b.op_self hc).star_eq]
      conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_right (C (s*Complex.I))]
      rw [show (C (s*Complex.I)).adjoint = C (s*Complex.I) from hself]
      rfl
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),hi]
    have hx := norm_inner_le_norm (𝕜 := ℂ) x ((T * B.multiplier * T) x)
    refine (RCLike.re_le_norm (K := ℂ) _).trans (le_trans hx ?_)
    calc
      _ ≤ ‖x‖ * (rate Q b.plane s * ‖x‖) := mul_le_mul_of_nonneg_left
        ((T * B.multiplier * T).le_of_opNorm_le hs' x) (norm_nonneg _)
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rwa [mul_pow,Real.sq_sqrt hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
