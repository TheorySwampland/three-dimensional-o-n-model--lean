module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Signal

/-! The visit-count numerator and the angular mass are increasing in every
radius. This allows a single inverse-moment estimate below the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory Angular
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d y : V → ℝ}

def visitWeight (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) :=
  mass d (plus u v J s d) + visitMass u v J s d i

variable (h : Network u v J D) (s : E → ℝ)
include h

theorem plus_pos (d w : V → ℝ) : 0 < plus u v J s d w := by
  rw [plus_eq]
  exact mul_pos (Z_pos h s _) (Z_pos h 0 _)

theorem tailMass_nonneg (hd : d ∈ Icc 0 1) (i : V) (K : ℝ) :
    0 ≤ tailMass u v J s d i K :=
  integral_nonneg fun q => mul_nonneg (plus_pos h s _ _).le
    (tail_nonneg h s (share_mem hd q).1.1 i K)

theorem visitMass_nonneg (hd : d ∈ Icc 0 1) (i : V) :
    0 ≤ visitMass u v J s d i :=
  integral_nonneg fun q => mul_nonneg (plus_pos h s _ _).le
    (visits_nonneg h s (share_mem hd q).1.1 i)

theorem visitWeight_nonneg (hd : d ∈ Icc 0 1) (i : V) :
    0 ≤ visitWeight u v J s d i :=
  add_nonneg (mass_pos h.strength u v s d).le (visitMass_nonneg h s hd i)

theorem continuous_visitWeight (i : V) : Continuous fun d => visitWeight u v J s d i :=
  (continuous_mass _ _ _ _).add (continuous_visitMass h s i)

private theorem term_mono (hd : 0 ≤ d) (hy : d ≤ y) (m : Flow E) :
    term u v J s d m ≤ term u v J s y m :=
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hd i) _)
    (fun i _ => pow_le_pow_left₀ (hd i) (hy i) _)) (atom_nonneg h s m)

private theorem Z_mono (hd : 0 ≤ d) (hy : d ≤ y) :
    Z u v J s d ≤ Z u v J s y :=
  hasSum_le (term_mono h s hd hy) (hasSum_term u v J s hd) (hasSum_term u v J s (hd.trans hy))

private theorem visit_mono (hd : 0 ≤ d) (hy : d ≤ y) (i : V) :
    visits u v J s d i * Z u v J s d ≤ visits u v J s y i * Z u v J s y :=
  hasSum_le (fun m => mul_le_mul_of_nonneg_right (term_mono h s hd hy m) (Nat.cast_nonneg _))
    (hasSum_visits h s d i) (hasSum_visits h s y i)

theorem visitWeight_mono (i : V) (hd : d ∈ Icc 0 1) (hy : d ≤ y) :
    visitWeight u v J s d i ≤ visitWeight u v J s y i := by
  have hc := (plus_weight u v h.strength s y).cont.comp (x_cont y)
  have hx (q) : x d q ≤ x y q := fun j => mul_le_mul_of_nonneg_right (hy j) (q j).property.1
  have hz (q : V → I) : Z u v J 0 (d - x d q) ≤ Z u v J 0 (y - x y q) := by
    refine Z_mono h 0 (share_mem hd q).2.1 fun j => ?_
    simp only [Pi.sub_apply, x, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_right (hy j) (sub_nonneg.mpr (q j).property.2)
  apply add_le_add
  · refine integral_mono_of_nonneg (.of_forall fun _ => (plus_pos h s _ _).le)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun q => ?_)
    simp only [plus_eq]
    exact mul_le_mul (Z_mono h s (share_mem hd q).1.1 (hx q)) (hz q) (Z_pos h 0 _).le
      (Z_pos h s _).le
  · have hv := hc.mul ((Angular.continuous_visits h s i).comp (x_cont y))
    refine integral_mono_of_nonneg (.of_forall fun q => mul_nonneg (plus_pos h s _ _).le
      (visits_nonneg h s (share_mem hd q).1.1 i))
      (hv.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun q => ?_)
    simp only [plus_eq]
    rw [mul_comm _ (visits _ _ _ _ _ i), mul_comm _ (visits _ _ _ _ (x y q) i), ← mul_assoc,
      ← mul_assoc]
    have hp := mul_nonneg (visits_nonneg h s (share_mem hd q).1.1 i) (Z_pos h s (x d q)).le
    have hm := visit_mono h s (share_mem hd q).1.1 (hx q) i
    exact mul_le_mul hm (hz q) (Z_pos h 0 _).le (hp.trans hm)

theorem visitWeight_le (hd : d ∈ Icc 0 1) (i : V) (K : ℕ) :
    visitWeight u v J s d i ≤ (1+(K:ℝ)) * mass d (plus u v J s d) + tailMass u v J s d i K := by
  have hc := (plus_weight u v h.strength s d).cont.comp (x_cont d)
  have hi : Integrable (fun q => (K:ℝ) * plus u v J s d (x d q)) volume :=
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have hj : Integrable (fun q => plus u v J s d (x d q) * tail u v J s (x d q) i K) volume :=
    (hc.mul ((Angular.continuous_tail h s i K).comp (x_cont d))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [visitWeight, add_mul, one_mul, add_assoc]
  refine add_le_add_right ?_ _
  rw [Split.mass, tailMass, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono_of_nonneg (.of_forall fun q => mul_nonneg (plus_pos h s _ _).le
    (visits_nonneg h s (share_mem hd q).1.1 i)) (hi.add hj) (.of_forall fun q => ?_)
  dsimp only
  rw [mul_comm (K:ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (visits_le_tail h s (share_mem hd q).1.1 i (Nat.cast_nonneg K))
    (plus_pos h s _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
