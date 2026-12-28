module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Estimate

/-! Iterate the marked-vertex inequality within the radial cap. A comparison
with the doubled rates removes the error after sending the number of steps
to infinity. Each remaining request costs the response at the same coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Walk

open StatisticalMechanics Filter MeasureTheory NonGaussian
open Stress.Fixed.Gap.Arm.Band
open Stress.Fixed.Gap.Arm.Band.Path
open scoped Topology

variable {Ω S T : Finset Site} {p : Node Ω → ℝ} {x z : Node Ω}
    {l : Requests Ω} {d c δ : ℝ}

private theorem action_le {F G : (Node Ω → ℝ) → ℝ} (hp : Capped d S T p)
    (x : Node Ω) (hf : Continuous F) (hg : Continuous G)
    (hb : ∀ q, Capped d S T q → F q ≤ G q) :
    action S T p x F ≤ action S T p x G := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hs := continuous_shrink S T x p
  have hD := continuous_density S T x
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hD.mul (hf.comp hs)).intervalIntegrable _ _)
    ((hD.mul (hg.comp hs)).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hb _ (hp.reduce x ht))
      (density_nonneg _ _ _ ht.1))

private theorem advance (M : Model Ω S T) (hx : x ≠ z)
    (hp : Capped d S T p) {e : ℝ}
    (h : ∀ y q, Capped d S T q →
      source M (rate M) y z l q ≤ c * source M (rate M) y z [] q +
        (2*e) * source M (doubled (rate M)) y z [] q) :
    source M (rate M) x z l p ≤ c * source M (rate M) x z [] p +
      e * source M (doubled (rate M)) x z [] p := by
  rw [source_eq_action M (loopFree M) hx, source_eq_action M (loopFree_double M) hx,
    ← action_linear S T p x (continuous_step M (rate M) x z [])
      (continuous_step M (doubled (rate M)) x z [])]
  refine (source_le_action M (loopFree M) (rate_nonneg M) hx l hp.legal).trans
    (action_le hp x (continuous_step M _ _ _ _) ?_ ?_)
  · exact (continuous_const.mul (continuous_step M _ _ _ _)).add
      (continuous_const.mul (continuous_step M _ _ _ _))
  · exact fun q hq => step_compare (c := c) (d := e) M (rate_nonneg M) x z l q
      (fun y => h y q hq)

private def error (M : Model Ω S T) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * ∏ e, Real.exp (rate M e)

private theorem iterate (M : Model Ω S T) (hc : 0 ≤ c)
    (hz : z.2.val ∈ S ∪ T) (h : ∀ q, Capped d S T q → sum M q l ≤ c * sum M q []) (n : ℕ) :
    ∀ y q, Capped d S T q → source M (rate M) y z l q ≤
      c * source M (rate M) y z [] q +
        error M n * source M (doubled (rate M)) y z [] q := by
  induction n with
  | zero =>
    intro y q hq
    refine (source_double M (rate_nonneg M) y z l hq.legal).trans ?_
    rw [error, pow_zero, one_mul]
    exact le_add_of_nonneg_left
      (mul_nonneg hc (source_nonneg M (rate_nonneg M) _ _ _ hq.legal))
  | succ n ih =>
    intro y q hq
    by_cases he : y = z
    · subst y
      refine (terminal_le M hq.legal hz (h q hq)).trans (le_add_of_nonneg_right ?_)
      have hd : 0 ≤ doubled (rate M) := fun e => mul_nonneg zero_le_two (rate_nonneg M e)
      exact mul_nonneg (by unfold error; positivity) (source_nonneg M hd z z [] hq.legal)
    have hh : 2 * error M (n+1) = error M n := by
      rw [error, error, pow_succ]
      ring
    apply advance M he hq
    rwa [hh]

theorem peel (M : Model Ω S T) (hc : 0 ≤ c) (hp : Capped d S T p)
    (hx : x.2.val ∈ S ∪ T) (hz : z.2.val ∈ S ∪ T) (hne : x ≠ z)
    (h : ∀ q, Capped d S T q → sum M q l ≤ c * sum M q []) :
    sum M p ((x,z) :: l) ≤ c * sum M p [(x,z)] := by
  apply unmark M hp.legal hx hne l
  have ht : Tendsto (error M) atTop (𝓝 0) := by
    simpa only [zero_mul] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (∏ e, Real.exp (rate M e))
  have hh := (ht.mul_const (source M (doubled (rate M)) x z [] p)).const_add
    (c * source M (rate M) x z [] p)
  rw [zero_mul, add_zero] at hh
  exact ge_of_tendsto hh (Eventually.of_forall fun n => iterate M hc hz h n x p hp)

theorem bound (h : Response (betaChi * d * d) Ω S T δ) (hs : Disjoint S T)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (M : Model Ω S T)
    (l : Requests Ω) (hl : ∀ a ∈ l, Across S T a) :
    ∀ p, Capped d S T p → sum M p l ≤ (2 * δ) ^ l.length * sum M p [] := by
  induction l with
  | nil => intro p _; simp
  | cons a l ih =>
    rintro p hp
    rcases a with ⟨⟨i,x⟩,⟨j,y⟩⟩
    have he : i = j ∧ x.val ∈ S ∧ y.val ∈ T := hl _ List.mem_cons_self
    obtain ⟨rfl, hx, hy⟩ := he
    have hh : (i,x) ≠ (i,y) := by
      intro e
      have hxy : x = y := congrArg Prod.snd e
      exact Finset.disjoint_left.mp hs hx (hxy.symm ▸ hy)
    have hpow : 0 ≤ (2 * δ) ^ l.length := by positivity
    have hu := peel M hpow hp (Finset.mem_union.mpr (.inl hx))
      (Finset.mem_union.mpr (.inr hy)) hh (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, pow_succ, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (Pair.bound M hd hp hs h i hx hy) hpow)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Walk
end
