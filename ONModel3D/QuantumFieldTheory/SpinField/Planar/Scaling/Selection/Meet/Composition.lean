module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
import Mathlib.Tactic.Positivity

/-! Uniform estimates for finite compositions of moving expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open FormalMultilinearSeries

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {y v : ι → E} {p : ι → FormalMultilinearSeries ℝ E F}
    {q : ι → FormalMultilinearSeries ℝ F G}

private theorem term_sub_le (hp : BoundedCoeff l p) (i : ℕ)
    (hy : Tendsto y l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    (fun s => term p i y s - term p i v s) =O[l] fun s => y s - v s := by
  obtain ⟨C, hc, hb⟩ := (hp i).exists_pos
  apply IsBigO.of_bound (C * i)
  filter_upwards [hb.bound, hy.norm.eventually_le_const (show ‖(0:E)‖ < 1 by simp),
    hv.norm.eventually_le_const (show ‖(0:E)‖ < 1 by simp)] with s hs hy' hv'
  rw [norm_one, mul_one] at hs
  let u (x : E) := (fun _ : Fin i => x)
  have hu (x : E) : ‖u x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg
    (norm_nonneg _)).mpr fun _ => le_rfl
  refine ((p s i).norm_image_sub_le (u (y s)) (u (v s))).trans ?_
  rw [Fintype.card_fin]
  have h₁ : max ‖u (y s)‖ ‖u (v s)‖ ≤ 1 :=
    max_le ((hu _).trans hy') ((hu _).trans hv')
  have h₂ : ‖u (y s) - u (v s)‖ ≤ ‖y s - v s‖ := hu (y s - v s)
  apply mul_le_mul _ h₂ (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_trans (norm_nonneg _) (le_max_left _ _)) h₁)).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))

/-- The Lipschitz constant may depend on the cutoff but is independent of
the visit and of the relative sizes of the arguments. -/
theorem BoundedCoeff.jet_sub (hp : BoundedCoeff l p) (k : ℕ)
    (hy : Tendsto y l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    (fun s => jet p k y s - jet p k v s) =O[l] fun s => y s - v s := by
  simp only [jet_eq_sum, ← sum_sub_distrib]
  exact IsBigO.fun_sum (A := fun i s => term p i y s - term p i v s)
    fun i _ => term_sub_le hp i hy hv

private theorem comp_term (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    {n : ℕ} (c : Composition n) (y : ι → E) :
    (fun s => (q s).compAlongComposition (p s) c (fun _ => y s)) =O[l]
      fun s => ‖y s‖ ^ n := by
  have hprod : (fun s => ∏ i, ‖p s (c.blocksFun i)‖) =O[l] fun _ => (1 : ℝ) := by
    simpa only [prod_const_one] using IsBigO.finsetProd (s := univ)
      (f := fun i s => ‖p s (c.blocksFun i)‖) (g := fun _ _ => (1 : ℝ))
      (l := l) (fun i _ => (hp _).norm_left)
  have ha : (fun s => (q s).compAlongComposition (p s) c) =O[l] fun _ => (1 : ℝ) := by
    refine (IsBigO.of_norm_le fun s => (q s).compAlongComposition_norm (p s) c).trans ?_
    simpa only [one_mul] using (hq c.length).norm_left.mul hprod
  have hb (s : ι) : ‖(q s).compAlongComposition (p s) c (fun _ => y s)‖ ≤
      ‖(q s).compAlongComposition (p s) c‖ * ‖y s‖ ^ n := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      ((q s).compAlongComposition (p s) c).le_opNorm (fun _ => y s)
  refine (IsBigO.of_norm_le hb).trans ?_
  simpa only [one_mul] using ha.norm_left.mul (isBigO_refl (fun s => ‖y s‖ ^ n) l)

/-- Formal substitution with a centered inner polynomial is accurate to the
first omitted degree. Mathlib's composition sum indexes the *actual* finite
evaluation. Removing the pieces of low total degree leaves a fixed finite sum. -/
theorem BoundedCoeff.compose (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (h₀ : ∀ s, p s 0 = 0) (hy : Tendsto y l (𝓝 0)) (k : ℕ) :
    (fun s => jet q k (jet p k y) s - jet (fun t => (q t).comp (p t)) k y s)
      =O[l] fun s => ‖y s‖ ^ (k+1) := by
  classical
  let U := compPartialSumTarget 0 (k+1) (k+1)
  let V : Finset (Σ n, Composition n) := (range (k+1)).sigma fun _ => univ
  have hVU : V ⊆ U := by
    intro i hi
    have hi' := mem_range.mp (mem_sigma.mp hi).1
    exact mem_compPartialSumTarget_iff.mpr
      ⟨Nat.zero_le _, i.2.length_le.trans_lt hi', fun j => (i.2.blocksFun_le j).trans_lt hi'⟩
  let A (i : Σ n, Composition n) (s : ι) :=
    (q s).compAlongComposition (p s) i.2 (fun _ => y s)
  have htail : (fun s => ∑ i ∈ U \ V, A i s) =O[l] fun s => ‖y s‖ ^ (k+1) := by
    apply IsBigO.fun_sum (A := A)
    intro i hi
    have hk : k + 1 ≤ i.1 := le_of_not_gt fun h =>
      (mem_sdiff.mp hi).2 (mem_sigma.mpr ⟨mem_range.mpr h, mem_univ _⟩)
    exact (comp_term hp hq i.2 y).trans (norm_power hy hk)
  apply htail.congr_left
  intro s
  rw [sum_sdiff_eq_sub hVU]
  have hp₀ : jet p k y s = ∑ i ∈ Ico 1 (k+1), p s i (fun _ => y s) := by
    rw [sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.zero_le _)), sum_range_one, h₀ s]
    simp only [_root_.zero_apply, sub_zero]
    rfl
  congr 1
  · change _ = (q s).partialSum (k+1) (jet p k y s)
    rw [hp₀, comp_partialSum]
  · unfold V
    rw [sum_sigma]
    simp only [jet_eq_sum, term, FormalMultilinearSeries.comp,
      sum_apply, A]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
