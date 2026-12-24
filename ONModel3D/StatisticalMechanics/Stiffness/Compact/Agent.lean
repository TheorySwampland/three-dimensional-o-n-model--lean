module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Small
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row

/-! A random array read at random representatives. If the displacement of the
representative has a stretched exponential tail, then all moments stay bounded.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open Frozen (stretched summable_stretched stretched_nonneg)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {b B : ℝ}
  {U : Site → Ω → ℝ} {π : Ω → Site → Site}

/-- Random representatives with a stretched exponential tail of the displacement. -/
structure Nearby (μ : Measure Ω) (b B : ℝ) (π : Ω → Site → Site) : Prop where
  measurable : ∀ x y, MeasurableSet {ω | π ω x = y}
  rate : 0 < b
  tail : ∀ x (l : ℕ), μ.real {ω | (l:ℝ) ≤ dist (π ω x) x} ≤ B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))

theorem dist_eq_natCast (x y : Site) : ∃ l : ℕ, dist x y = l := by
  refine ⟨Finset.univ.sup fun i => (x i - y i).natAbs, le_antisymm ?_ ?_⟩
  · refine (dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun i => ?_
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => (x i - y i).natAbs
    rw [hi]
    refine le_trans (le_of_eq ?_) (dist_le_pi_dist x y i)
    rw [Int.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]

/-- The bounds for the moments after the change to representatives. -/
def moved (b B : ℝ) (m : ℕ → ℝ) (q : ℕ) : ℝ :=
  √B * √(m (2 * q)) * ∑' z, stretched (b / 2) z

theorem Nearby.fiber [IsProbabilityMeasure μ] (h : Nearby μ b B π) (x y : Site) :
    √(μ.real {ω | π ω x = y}) ≤ √B * stretched (b / 2) (y - x) := by
  obtain ⟨l, hl⟩ := dist_eq_natCast y x
  have h1 : μ.real {ω | π ω x = y} ≤ B * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ))) := by
    refine (measureReal_mono fun ω hω => ?_).trans (h.tail x l)
    rw [Set.mem_ofPred_eq, ← hl, show π ω x = y from hω]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans h1) (Real.exp_pos _)
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hB, stretched, ← dist_eq_norm, hl]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1
  ring

theorem Nearby.moderate [IsProbabilityMeasure μ] (h : Nearby μ b B π)
    (hU : ∀ x, Moderate μ m (U x)) (x : Site) :
    Moderate μ (moved b B m) fun ω => U (π ω x) ω := by
  let A (y : Site) : Set Ω := {ω | π ω x = y}
  have hA (y : Site) : MeasurableSet (A y) := h.measurable x y
  have hun : ⋃ y, A y = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨π ω x, rfl⟩
  have hd : Pairwise fun y z => Disjoint (A y) (A z) := fun y z hyz =>
    Set.disjoint_left.mpr fun ω hy hz => hyz (Eq.trans (Eq.symm hy) hz)
  have he (y : Site) : (fun ω => U (π ω x) ω) =ᵐ[μ.restrict (A y)] U y := by
    filter_upwards [ae_restrict_mem (hA y)] with ω hω
    rw [show π ω x = y from hω]
  have hm : AEStronglyMeasurable (fun ω => U (π ω x) ω) μ := by
    rw [← Measure.restrict_univ (μ := μ), ← hun, aestronglyMeasurable_iUnion_iff]
    exact fun y => ((hU y).measurable.mono_measure Measure.restrict_le_self).congr (he y).symm
  have hs : Summable fun y => stretched (b / 2) (y - x) :=
    (summable_stretched (half_pos h.rate)).comp_injective (sub_left_injective)
  have hp (q : ℕ) (y : Site) : ∫ ω in A y, |U (π ω x) ω| ^ q ∂μ ≤
      √B * √(m (2 * q)) * stretched (b / 2) (y - x) := by
    have h1 : ∫ ω in A y, |U (π ω x) ω| ^ q ∂μ = ∫ ω, (A y).indicator (fun ω => |(|U y ω| ^ q)|) ω ∂μ := by
      rw [integral_indicator (hA y)]
      refine integral_congr_ae ?_
      filter_upwards [he y] with ω hω
      rw [hω]
      exact (abs_of_nonneg (pow_nonneg (abs_nonneg _) q)).symm
    have hq : Moderate μ (fun k => m (q * k)) fun ω => |U y ω| ^ q := by
      refine ⟨(hU y).measurable.norm.pow q, fun k => ?_, fun k => ?_⟩
      · simpa only [abs_pow, abs_abs, ← pow_mul] using (hU y).integrable (q * k)
      · simpa only [abs_pow, abs_abs, ← pow_mul] using (hU y).le (q * k)
    rw [h1]
    refine (integral_indicator_le hq (hA y).nullMeasurableSet le_rfl).trans ?_
    rw [mul_comm q 2]
    calc √(μ.real (A y)) * √(m (2 * q)) ≤ √B * stretched (b / 2) (y - x) * √(m (2 * q)) :=
          mul_le_mul_of_nonneg_right (h.fiber x y) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hon (q : ℕ) (y : Site) : IntegrableOn (fun ω => |U (π ω x) ω| ^ q) (A y) μ := by
    refine ((hU y).integrable q).integrableOn.congr ?_
    filter_upwards [he y] with ω hω
    rw [hω]
  have hsum (q : ℕ) : Summable fun y => ∫ ω in A y, |U (π ω x) ω| ^ q ∂μ :=
    (hs.mul_left _).of_nonneg_of_le
      (fun y => integral_nonneg fun ω => pow_nonneg (abs_nonneg _) q) (hp q)
  have hi (q : ℕ) : Integrable (fun ω => |U (π ω x) ω| ^ q) μ := by
    rw [← integrableOn_univ, ← hun]
    refine integrableOn_iUnion_of_summable_integral_norm (hon q) ?_
    simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using hsum q
  refine ⟨hm, hi, fun q => ?_⟩
  have hint : ∫ ω, |U (π ω x) ω| ^ q ∂μ = ∑' y, ∫ ω in A y, |U (π ω x) ω| ^ q ∂μ := by
    rw [← integral_iUnion hA hd (by rw [hun]; exact (hi q).integrableOn), hun, setIntegral_univ]
  rw [hint, moved, ← tsum_mul_left]
  refine ((hsum q).tsum_le_tsum (hp q) (hs.mul_left _)).trans_eq ?_
  exact (Equiv.subRight x).tsum_eq fun z => √B * √(m (2 * q)) * stretched (b / 2) z

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
