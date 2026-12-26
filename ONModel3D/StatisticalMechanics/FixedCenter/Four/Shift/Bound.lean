module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Reading
import Mathlib.Tactic.Linarith

/-! Pointwise bounds on the angular statistic and transfer of a
record-measurable envelope to the corresponding conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open MeasureTheory Leaf PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem signal_bound (u v : E → V) {α T : Side E → ℝ} (ha : 0 ≤ α) {s : ℝ} (hs : 0 < s)
    (ht : Pos T) (b : Bool) (x : Vertex V E → Circle) (i : Side E) :
    |signal u v α s T b x i| ≤ 2 * strength α s T (i,b) := by
  let q := charge u v
  have hA := strength_nonneg ha hs ht.nonneg
  have h1 : |XY.re (q (i,b) x)| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  have h2 := XY.fourier_nonneg q hA (q (i,b))
  have h3 := XY.Current.fourier_le_one q (strength α s T) (q (i,b))
  rw [signal_eq, M, ← mul_sub, abs_mul, abs_of_nonneg (hA _), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (hA _)
  rw [abs_of_nonneg h2]
  linarith only [h1,h3]

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {H T : Ω → Side E → ℝ} {r : Ω → Γ} {m τ : Γ → Side E → ℝ} {K B s y : ℝ}
  {ν μ : Measure Ω}

omit [DecidableEq E] in
theorem Reads.bound (h : Reads ν r H m) (hτ : Measurable τ)
    (hr : ∀ᵐ ω ∂ν, τ (r ω) = T ω) (hk : ∀ᵐ ω ∂ν, ∀ i, |H ω i| ≤ K * T ω i) :
    ∀ᵐ ω ∂ν, ∀ i, |m (r ω) i| ≤ K * T ω i := by
  refine ae_all_iff.mpr fun i => ?_
  let l (x : Γ) : ℝ := if K * τ x i < |m x i| then (if 0 ≤ m x i then 1 else -1) else 0
  have hm : Measurable fun x => m x i := (measurable_pi_apply _).comp h.mean
  have ht : Measurable fun x => τ x i := (measurable_pi_apply _).comp hτ
  have hl : Measurable l :=
    Measurable.ite (measurableSet_lt (measurable_const.mul ht) hm.abs)
      (Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const)
      measurable_const
  have hb (x) : |l x| ≤ 1 := by unfold l; split_ifs <;> simp
  have hu : AEStronglyMeasurable (fun ω => l (r ω)) ν := (hl.comp h.record).aestronglyMeasurable
  have hv : ∀ᵐ ω ∂ν, ‖l (r ω)‖ ≤ 1 := ae_of_all _ fun _ => hb _
  have h1 (ω) : l (r ω) * H ω i ≤ |H ω i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  have h2 (ω) (ha : K * τ (r ω) i < |m (r ω) i|) :
      l (r ω) * m (r ω) i = |m (r ω) i| := by
    simp only [l, ite_eq_left ha]
    split
    · next h0 => rw [one_mul, abs_of_nonneg h0]
    · next h0 => rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
  have h0 : ∀ᵐ ω ∂ν, 0 ≤ l (r ω) * m (r ω) i - l (r ω) * H ω i := by
    filter_upwards [hr,hk] with ω hR hK
    by_cases ha : K * τ (r ω) i < |m (r ω) i|
    · rw [h2 ω ha]
      rw [hR] at ha
      exact sub_nonneg.mpr ((h1 ω).trans ((hK i).trans ha.le))
    simp [l,ha]
  have hA := (h.projected i).bdd_mul hu hv
  have hB := (h.raw i).bdd_mul hu hv
  have he := (integral_eq_zero_iff_of_nonneg_ae h0 (hA.sub' hB)).mp (by
    rw [integral_sub hA hB, h.identity i l hl hb, sub_self])
  filter_upwards [hr,hk,he] with ω hR hK heq
  by_contra! ha
  have hh := h2 ω (by rwa [hR])
  change l (r ω) * m (r ω) i - l (r ω) * H ω i = 0 at heq
  linarith only [hh,heq,h1 ω,hK i,ha]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
