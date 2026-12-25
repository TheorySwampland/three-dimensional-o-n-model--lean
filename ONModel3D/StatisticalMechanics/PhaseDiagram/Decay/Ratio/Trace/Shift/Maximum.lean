module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Model

/-! The maximum of the one-sided integrals over the translates of a whole word, the second
estimate of summable/collar.md (5). The maximum is bounded record by record by the squares of
finitely many mixed differences, whose integrals converge to reflected squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open Finset Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {k : Fin 3}
  {up : Bool} {D r : ℕ} {W : Word} {ω : ℕ → Measure Table}

/-- The sum over the translates and the three directions. -/
def total (r : ℕ) (f : Bool → Bool → Bool → Site → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ e : Bool, cost r a * cost r b * cost r e * ∑ y ∈ box r, f a b e y

theorem total_mono {f g : Bool → Bool → Bool → Site → ℝ} (h : ∀ a b e, ∀ y ∈ box r, f a b e y ≤ g a b e y) :
    total r f ≤ total r g :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (h a b e))
      (mul_nonneg (mul_nonneg (cost_nonneg r a) (cost_nonneg r b)) (cost_nonneg r e))

theorem top_le (A : Table) (W : Word) :
    top r W A ^ 2 ≤ total r fun a b e y => read A (mixture a b e y W) ^ 2 := by
  have := box_inhabited r
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x : box r => |read A (move x W)|)
  rw [top, ← hx, sq_abs]
  have h := cube_le (fun y => read A (move y W)) x.2
  simp only [total, read_mixture]
  exact h

theorem box_card (r : ℕ) : ((box r).card : ℝ) = (2 * r + 1) ^ 3 := by
  have h := box_split r fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, segment_card] at h
  rw [h]
  ring

/-- The reflected squares of all differences together. -/
theorem total_gain {P : ℕ} (hP : 1 ≤ P) (hr : 2 * r + 1 ≤ 3 * P) {Q : ℝ} (hQ : 0 ≤ Q) :
    total r (fun a b e _ => (gain P e * gain P b * gain P a) ^ 2 * Q) ≤ (2 + 2 * 432 ^ 2) ^ 3 * Q := by
  have hP0 : (0:ℝ) < P := by exact_mod_cast hP
  have hn : (0:ℝ) < 2 * r + 1 := by positivity
  have h1 : total r (fun a b e _ => (gain P e * gain P b * gain P a) ^ 2 * Q) =
      ((2 * r + 1) * ∑ a : Bool, cost r a * gain P a ^ 2) ^ 3 * Q := by
    simp only [total, sum_const, nsmul_eq_mul, box_card, Fintype.sum_bool]
    ring
  have h2 : (2 * r + 1) * ∑ a : Bool, cost r a * gain P a ^ 2 =
      2 + 2 * ((2 * r + 1) * (144 / P)) ^ 2 := by
    simp only [Fintype.sum_bool, cost, gain]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  have h3 : (2 * r + 1) * (144 / P) ≤ (432:ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hP0]
    have : (2 * r + 1 : ℝ) ≤ 3 * P := by exact_mod_cast hr
    linarith
  rw [h1, h2]
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) hQ
  linarith

theorem reflected_eq (W : Word) (m : ℤ) : reflected i j ν k (height up m) W W =
    form ν (face k up) (-m) (fun σ => (observe i j σ W).re) (fun σ => (observe i j σ W).re) +
      form ν (face k up) (-m) (fun σ => (observe i j σ W).im) (fun σ => (observe i j σ W).im) :=
  echo_eq (continuous_observe i j W) m

/-- The reflected square of a mixed difference of a word near the origin. -/
theorem mixture_reflected (hr : IsReflectionPositiveState ν.toMeasure) {c : ℤ}
    (hW : Graded (box (D / 4) : Set Site) c W) {P : ℕ} (hP : 1 ≤ P) (hD : 2 * (r + 3 * P) + 1 ≤ D)
    (a b e : Bool) {y : Site} (hy : y ∈ box r) :
    reflected i j ν k (height up (2 * D - 1)) (mixture a b e y W) (mixture a b e y W) ≤
      (gain P e * gain P b * gain P a) ^ 2 * reflected i j ν k (height up D) W W := by
  have hs (x) (hx : x ∈ box (D / 4)) : -(2 * ((D / 4 : ℕ):ℤ)) ≤ (face k up).ht x := by
    have := mem_box.mp hx k
    rw [face_ht]
    cases up <;> simp <;> omega
  have hd : DependsOn (fun σ => observe i j σ W) (box (D / 4) : Set Site) :=
    fun σ τ h => observe_local hW h
  have h1 := notch_form hr (k := k) (up := up) (D := D)
    ⟨Complex.continuous_re.comp (continuous_observe i j W), _,
      fun σ τ h => congrArg Complex.re (hd h), hs⟩ hP hD a b e hy
  have h2 := notch_form hr (k := k) (up := up) (D := D)
    ⟨Complex.continuous_im.comp (continuous_observe i j W), _,
      fun σ τ h => congrArg Complex.im (hd h), hs⟩ hP hD a b e hy
  rw [reflected_eq, reflected_eq, (observe_mixture a b e y W).1, (observe_mixture a b e y W).2,
    mul_add]
  exact add_le_add h1 h2

/-- summable/collar.md (5), the second estimate, for every reflection positive state. -/
theorem maximum (hr : IsReflectionPositiveState ν.toMeasure) (i j : Fin N) : Maximal i j ν := by
  intro _
  refine ⟨(2 + 2 * 432 ^ 2) ^ 3, by positivity, fun D r hr1 hD _ k up ω hω W hW η hη => ?_⟩
  set P := (D + 15) / 16 with hP
  have hP1 : 1 ≤ P := by omega
  have hrP : 2 * r + 1 ≤ 3 * P := by omega
  have hsD : 2 * (r + 3 * P) + 1 ≤ D := by omega
  have hin : ∀ a b e, ∀ y ∈ box r, Graded (side k up (2 * D - 1)) 1 (mixture a b e y W) :=
    fun a b e y hy => (mixture_graded hW a b e hy).mono (side_box (by omega))
  have hQ : 0 ≤ reflected i j ν k (height up D) W W :=
    reflected_nonneg hr (box (D / 4)).finite_toSet (side_near (by omega)) hW
  have hlim : Tendsto (fun L => total r fun a b e y => ∫ A, read A (mixture a b e y W) ^ 2 ∂ω L) atTop
      (𝓝 (total r fun a b e y =>
        reflected i j ν k (height up (2 * D - 1)) (mixture a b e y W) (mixture a b e y W))) := by
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun e _ =>
      Tendsto.const_mul _ (tendsto_finsetSum _ fun y hy => ?_)
    simpa only [sq] using hω.glue _ _ (hin a b e y hy) (hin a b e y hy)
  have hle := (total_mono (r := r) fun a b e y hy =>
    mixture_reflected (i := i) (j := j) (k := k) (up := up) hr hW hP1 hsD a b e hy).trans
      (total_gain hP1 hrP hQ)
  have hL : ∀ᶠ L in atTop, ∀ a b e, ∀ y ∈ box r,
      MemLp (fun A => read A (mixture a b e y W)) 2 (ω L) := by
    simp only [eventually_all]
    exact fun a b e => (eventually_all_finset _).mpr fun y hy => hω.square _ (hin a b e y hy)
  filter_upwards [hL, hlim.eventually (gt_mem_nhds (hle.trans_lt (lt_add_of_pos_right _ hη)))]
    with L h1 h2
  refine le_trans ?_ h2.le
  have h3 (a b e : Bool) : Integrable (fun A => ∑ y ∈ box r, read A (mixture a b e y W) ^ 2) (ω L) :=
    integrable_finsetSum _ fun y hy => (h1 a b e y hy).integrable_sq
  have h4 : ∫ A, total r (fun a b e y => read A (mixture a b e y W) ^ 2) ∂ω L =
      total r fun a b e y => ∫ A, read A (mixture a b e y W) ^ 2 ∂ω L := by
    simp only [total]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun e _ => (h3 a b e).const_mul _]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun e _ => (h3 a b e).const_mul _]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun e _ => (h3 a b e).const_mul _]
    refine sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun y hy => (h1 a b e y hy).integrable_sq]
  rw [← h4]
  refine integral_mono_of_nonneg (.of_forall fun A => sq_nonneg _) ?_ (.of_forall fun A => top_le A W)
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun e _ => (h3 a b e).const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
