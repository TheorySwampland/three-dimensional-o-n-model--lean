module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Speed
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two errors in the transport identity of the balanced potential: the derivatives
of the coefficients cost at most a constant times the norm of order six, and the
coefficients may be replaced by their limits, continuity/balance.md, before (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Span (sway)
open scoped ENNReal InnerProductSpace

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

theorem holder_square : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h (n : ℕ) (hn : 0 < n) : ((n:ℝ≥0∞))⁻¹ = ENNReal.ofReal ((n:ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  have h1 := h 3 (by norm_num)
  have h2 := h 6 (by norm_num)
  have h3 := h 2 (by norm_num)
  push_cast at h1 h2 h3
  rw [h1, h2, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

/-- The Hölder inequality for three factors with the orders 3, 6 and 2. -/
theorem abs_integral_window_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a G Φ : Ω → ℝ}
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ha : eLpNorm a 3 μ ≤ ENNReal.ofReal u)
    (hG : eLpNorm G 6 μ ≤ ENNReal.ofReal v) (hΦ : eLpNorm Φ 2 μ ≤ ENNReal.ofReal w)
    (ham : AEStronglyMeasurable a μ) (hGm : AEStronglyMeasurable G μ) (hΦm : AEStronglyMeasurable Φ μ) :
    |∫ ω, a ω * (G ω * Φ ω) ∂μ| ≤ u * v * w := by
  have := holder_square
  have h1 : eLpNorm (a • G) 2 μ ≤ ENNReal.ofReal (u * v) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) ham hGm).trans ?_
    rw [ENNReal.ofReal_mul hu]
    exact mul_le_mul' ha hG
  have h2 : eLpNorm ((a • G) • Φ) 1 μ ≤ ENNReal.ofReal (u * v * w) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (ham.smul hGm) hΦm).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hu hv)]
    exact mul_le_mul' h1 hΦ
  have e : ((a • G) • Φ) = fun ω => a ω * (G ω * Φ ω) := by
    funext ω
    simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul]
    ring
  rw [e] at h2
  have hm : AEStronglyMeasurable (fun ω => a ω * (G ω * Φ ω)) μ := ham.mul (hGm.mul hΦm)
  have h3 := integral_norm_eq_lintegral_eNorm hm
  simp only [Real.norm_eq_abs] at h3
  refine abs_integral_le_integral_abs.trans ?_
  rw [h3, ← eLpNorm_one_eq_lintegral_eNorm hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

/-- The norm of order three of a bounded function with a small mean. -/
theorem eLpNorm_three_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → ℝ} (ha : Measurable a) (h : ∀ ω, |a ω| ≤ 1) :
    eLpNorm a 3 μ ≤ ENNReal.ofReal ((∫ ω, |a ω| ∂μ) ^ (1/3 : ℝ)) := by
  have hi : Integrable (fun ω => |a ω|) μ := Integrable.of_bound ha.abs.aestronglyMeasurable 1
    (.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact h ω)
  have hle (ω) : |a ω| ^ 3 ≤ |a ω| :=
    (pow_le_pow_of_le_one (abs_nonneg _) (h ω) (by norm_num : 1 ≤ 3)).trans_eq (pow_one _)
  have hi3 : Integrable (fun ω => |a ω| ^ 3) μ :=
    hi.mono' (ha.abs.pow_const _).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle ω)
  have h0 : 0 ≤ ∫ ω, |a ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine eLpNorm_le_of_moment (k := 3) (by norm_num) ha.aestronglyMeasurable hi3
    (Real.rpow_nonneg h0 _) ((integral_mono hi3 hi hle).trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem measurable_pace' (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (g : Site → ℝ) (x : Site) :
    AEStronglyMeasurable (pace β E L R g x) (shade E ν).toMeasure :=
  (measurable_pace hβ E L R g x).aestronglyMeasurable

/-- The norm of order 30 of the random factor of the velocity. -/
theorem exists_pace_norm (hβ : 0 ≤ β) (hm : Compact.Moments β E ν)
    (hd : Span.HasDecay β E ν E.p) (ht : Retain.HasPowerTail β E ν E.p) (L : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℕ, 1 ≤ R → ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ x,
      eLpNorm (pace β E L R g x) 30 (shade E ν).toMeasure ≤ ENNReal.ofReal A := by
  obtain ⟨C, hC, h⟩ := exists_pace_moment hβ hm hd ht L 29
  refine ⟨C + 1, by positivity, fun R hR g hg x => ?_⟩
  obtain ⟨h1, h2⟩ := h R hR g hg x
  have e : (fun η => |pace β E L R g x η| ^ 30) = fun η => pace β E L R g x η ^ (29 + 1) := by
    funext η
    rw [abs_of_nonneg (pace_nonneg hβ E L R g x η)]
  refine eLpNorm_le_of_moment (k := 30) (by norm_num) (measurable_pace' hβ E L R g x)
    (by rw [e]; exact h1) (by positivity) ?_
  rw [e]
  refine h2.trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
  exact le_self_pow₀ (by linarith) (by norm_num)

/-- The transport identity with a coefficient, and the bound of the part where the
derivative falls on the coefficient. -/
theorem Sloped.balance {κ G : SpinConfiguration N → ℝ} {K D : Site → SpinConfiguration N → ℝ}
    {R : ℕ} {g : Site → ℝ} {A b B : ℝ} (hβ : 0 ≤ β) (ht : Transports β E ν)
    (hpos : Span.IsPositive β E ν) (hR : 1 ≤ R) (hg : ∀ x, |g x| ≤ 1) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hκ : Sloped E (reading L R) κ K)
    (hK : ∀ k ∈ reading L R,
      eLpNorm (fun η => sway E k η * K k η) low (shade E ν).toMeasure ≤ ENNReal.ofReal b)
    (hP : ∀ x, eLpNorm (pace β E L R g x) 30 (shade E ν).toMeasure ≤ ENNReal.ofReal A)
    (hG : HasGradient E ν G D) (hG6 : eLpNorm G 6 (shade E ν).toMeasure ≤ ENNReal.ofReal B) :
    Summable (fun x => ∫ η, velocity β 0 E (box (L * R)) g x η * (κ η * D x η)
      ∂(shade E ν).toMeasure) ∧
      |∑' x, ∫ η, velocity β 0 E (box (L * R)) g x η * (κ η * D x η) ∂(shade E ν).toMeasure -
        ∫ σ, κ (cover E σ) * (G (cover E σ) * ∑ y ∈ box (L * R), g y * ⟪E.q - E.p, (σ y).val⟫_ℝ)
          ∂ν.toMeasure| ≤ (R:ℝ) ^ 2 * ((reading L R).card * (A * b * B)) := by
  let S := reading L R
  let μ := (shade E ν).toMeasure
  let v := velocity β 0 E (box (L * R)) g
  have hR2 : (0:ℝ) < (R:ℝ) ^ 2 := by positivity
  let Z (x : Site) (η : SpinConfiguration N) : ℝ := (R:ℝ) ^ 2 * pace β E L R g x η
  have hvZ (x : Site) : ∀ᵐ η ∂μ, |v x η| ≤ sway E x η * Z x η := by
    filter_upwards [hpos] with η hη
    have h := abs_velocity_le_pace (E := E) (L := L) hβ hR hg (hη x).1
    rw [abs_div, abs_of_pos hR2, div_le_iff₀ hR2] at h
    refine h.trans_eq ?_
    ring
  have hGm := hG.measurable
  have hKm (x) : AEStronglyMeasurable (fun η => sway E x η * K x η) μ :=
    (measurable_sway E x).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_inner hpos (hκ.continuous_deriv x))
  have htri (x) (hx : x ∈ S) := integral_triple_le hA hb hB (hP x) (hK x hx) hG6
    (measurable_pace' hβ E L R g x) (hKm x) hGm
  have hZ1 (x) : Integrable (fun η => Z x η * G η) μ := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ η, |pace β E L R g x η| ≤ C := by
      refine ⟨(6 * β) ^ 2 * ((∑ y ∈ box (L * R), |g y|) / (R:ℝ) ^ 2) +
        6 * β * (6 * β + 1) * (box (L * R)).card, fun η => ?_⟩
      rw [abs_of_nonneg (pace_nonneg hβ E L R g x η)]
      refine add_le_add (mul_le_mul_of_nonneg_left (abs_bulk_le hβ E R _ g x η) (by positivity))
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (Finset.sum_le_sum fun y _ => (Span.portion_mem hβ E.p {y} x η).2).trans_eq (by simp)
    exact hG.integrable.1.bdd_mul ((measurable_pace hβ E L R g x).const_mul _).aestronglyMeasurable
      (.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR2]
        exact mul_le_mul_of_nonneg_left (hC η) hR2.le)
  have hZ2 (x) (hx : x ∈ S) : Integrable (fun η => Z x η * (sway E x η * K x η) * G η) μ := by
    refine ((htri x hx).1.const_mul ((R:ℝ) ^ 2)).congr (.of_forall fun η => ?_)
    change _ = (R:ℝ) ^ 2 * pace β E L R g x η * _ * _
    ring
  obtain ⟨h1, h2⟩ := hκ.transport (Q := box (L * R)) (d := g) (Z := Z) hβ ht hpos hG
    (fun x _ => hvZ x) (fun x _ => hZ1 x) hZ2
  refine ⟨h1, ?_⟩
  rw [← h2, sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (x) (hx : x ∈ S) : |∫ η, v x η * (K x η * G η) ∂μ| ≤ (R:ℝ) ^ 2 * (A * b * B) := by
    refine ((Real.norm_eq_abs _).symm.trans_le
      (norm_integral_le_of_norm_le (hZ2 x hx).abs ?_)).trans ?_
    · filter_upwards [hvZ x] with η hη
      have h5 : |v x η| ≤ |sway E x η * Z x η| := hη.trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)).trans_eq ?_
      simp only [abs_mul]
      ring
    · have e : (fun η => |Z x η * (sway E x η * K x η) * G η|) = fun η =>
          (R:ℝ) ^ 2 * |pace β E L R g x η * (sway E x η * K x η) * G η| := by
        funext η
        rw [← abs_of_pos hR2, ← abs_mul]
        refine congrArg abs ?_
        change (R:ℝ) ^ 2 * pace β E L R g x η * _ * _ = _
        ring
      rw [e, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htri x hx).2 hR2.le
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
