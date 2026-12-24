module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Polarized

/-! Moments of products of slots depend analytically on a relative translation of
two groups across a gap. Reflection of the lower group gives a reflected pairing
of tests on the positive side, whose diagonal values form a bounded Hankel kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}
  (w : Normal) (u : Fin n → Test)

/-- The reflected pairing of two groups of tests after a normal translation. -/
def gram (s t : Finset (Fin n)) (r : ℝ) : ℝ :=
  S.mean ((∏ i ∈ s, S.field (flip w (u i))) * ∏ i ∈ t, S.field (shift (r • w.vector) (u i)))

variable {u} (hu : ∀ i, Compact (u i))

include hu

theorem gram_add (s t : Finset (Fin n)) (a b : ℝ) : S.gram w u s t (a + b) =
    S.mean ((∏ i ∈ s, S.field (flip w (shift (a • w.vector) (u i)))) *
      ∏ i ∈ t, S.field (shift (b • w.vector) (u i))) := by
  rw [gram, ← S.stationary_mul (a • w.vector) s t
    (fun i => ((hu i).shift _).flip w) fun i => (hu i).shift _]
  simp only [flip_shift, map_smul, w.forward.reflected, smul_neg, shift_shift, neg_add_cancel,
    shift_zero, ← add_smul, add_comm b a]

theorem gram_symm (s t : Finset (Fin n)) (r : ℝ) : S.gram w u s t r = S.gram w u t s r := by
  have h := S.gram_add w hu t s 0 r
  have h' := S.gram_add w hu s t r 0
  rw [zero_add] at h
  rw [add_zero] at h'
  rw [h, h', ← S.mirror_mul w _ _ (fun i => ((hu i).shift _).flip w) fun i => (hu i).shift _]
  simp only [flip_flip]
  rw [mul_comm]

omit hu in
theorem continuous_gram (s t : Finset (Fin n)) : Continuous (S.gram w u s t) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  refine Conv.mean (Conv.mul (conv_const _) (Conv.prod _ fun i _ => conv_field fun a => ?_))
  exact (tendsto_shift (u i) _ a).comp
    ((continuous_id.smul continuous_const).tendsto r : Tendsto (fun r : ℝ => r • w.vector) _ _)

theorem gram_bound (s t : Finset (Fin n)) (r : ℝ) : |S.gram w u s t r| ≤
    Real.sqrt (S.mean ((∏ i ∈ s, S.field (flip w (u i)))^2)) *
      Real.sqrt (S.mean ((∏ i ∈ t, S.field (u i))^2)) := by
  have h := S.stationary_mul (r • w.vector) t t hu hu
  rw [← sq, ← sq] at h
  rw [← h]
  exact S.abs_mean_mul_le _ _

theorem gram_positive (hp : ∀ i b y, w.level y ≤ 0 → u i b y = 0) {J : Type} [Fintype J]
    (a r : J → ℝ) (hr : ∀ j, 0 ≤ r j) (s : J → Finset (Fin n)) :
    0 ≤ ∑ j, ∑ k, a j * a k * S.gram w u (s j) (s k) (r j + r k) := by
  have h := S.positive w J a s (fun j i => shift (r j • w.vector) (u i))
    (fun j i => (hu i).shift _) fun j i b y hy => by
      rw [shift_apply]
      refine hp i b _ ?_
      rw [w.level_sub, w.level_smul]
      linarith only [hy, mul_nonneg (hr j) w.level_pos.le]
  refine h.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [S.gram_add w hu, mul_comm (a j), mul_comm (∏ i ∈ s k, _)]

theorem analytic_gram (hp : ∀ i b y, w.level y ≤ 0 → u i b y = 0) (s t : Finset (Fin n)) :
    AnalyticOnNhd ℝ (S.gram w u s t) (Set.Ioi 0) :=
  analytic_of_polarized (fun i j : Bool => S.gram w u (cond i s t) (cond j s t))
    (fun _ _ r _ => S.gram_symm w hu _ _ r)
    (fun _ _ => (S.continuous_gram w _ _).continuousOn)
    (fun _ _ => ⟨_, fun r _ => S.gram_bound w hu _ _ r⟩)
    (fun _ _ a r hr k => S.gram_positive w hu hp a r hr fun j => cond (k j) s t) true false

omit hu

/-- A function vanishing on an open side of a level also vanishes on the level. -/
theorem zero_of_side {L : RealTest →ₗ[ℝ] Test} (hL : IsSlot L) (w : Normal) {ε a : ℝ}
    (hε : ε ≠ 0) {f : RealTest} (hf : ∀ y, a < ε * w.level y → f y = 0) (b : Option (Fin 3))
    {y : Point 2} (hy : a ≤ ε * w.level y) : L f b y = 0 := by
  have ho : IsOpen {y | a < ε * w.level y} :=
    isOpen_lt continuous_const (continuous_const.mul w.continuous_level)
  have hz := hL.local_zero _ ho f hf b
  have hp : Tendsto (fun r : ℝ => y + (r * ε) • w.vector) (𝓝[>] 0) (𝓝 y) := by
    have h : Continuous fun r : ℝ => y + (r * ε) • w.vector := by fun_prop
    simpa only [zero_mul, zero_smul, add_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_nhds_unique (((L f b).continuous.tendsto y).comp hp)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (hz _ ?_).symm
  change a < ε * w.level (y + (r * ε) • w.vector)
  rw [w.level_add, w.level_smul]
  have h1 : 0 < r := hr
  have h2 := mul_pos (mul_pos h1 (sq_pos_of_ne_zero hε)) w.level_pos
  linarith only [hy, h2]

/-- Moments of slots are analytic across a gap. -/
theorem gapAnalytic {L : Fin n → RealTest →ₗ[ℝ] Test} (hL : ∀ i, IsSlot (L i)) :
    GapAnalytic (S.form L) := by
  classical
  intro w s a f hf hs
  let z := (-a / w.level w.vector) • w.vector
  have hz : w.level z = -a := by
    rw [w.level_smul, div_mul_cancel₀ _ w.level_pos.ne']
  let v (i : Fin n) : Test := shift z (L i (f i))
  have hv (i) : Compact (v i) := ((hL i).compact (hf i)).shift z
  let u (i : Fin n) : Test := if i ∈ s then v i else flip w (v i)
  have hu (i) : Compact (u i) := by
    by_cases h : i ∈ s
    · simpa only [u, h, ite_true] using hv i
    · simpa only [u, h, ite_false] using (hv i).flip w
  have hlow {i : Fin n} (hi : i ∉ s) (b) (y : Point 2) (hy : 0 ≤ w.level y) : v i b y = 0 := by
    refine zero_of_side (hL i) w one_ne_zero (a := a) (fun x hx => ?_) b ?_
    · by_contra h
      exact (hs.1 i hi x h).not_gt (by rwa [one_mul] at hx)
    · rw [one_mul, w.level_sub, hz]
      linarith only [hy]
  have hhigh {i : Fin n} (hi : i ∈ s) (b) (y : Point 2) (hy : w.level y ≤ 0) : v i b y = 0 := by
    refine zero_of_side (hL i) w (ε := -1) (by norm_num) (a := -a) (fun x hx => ?_) b ?_
    · by_contra h
      have := hs.2 i hi x h
      linarith only [this, hx]
    · rw [w.level_sub, hz]
      linarith only [hy]
  have hp (i b y) (hy : w.level y ≤ 0) : u i b y = 0 := by
    by_cases h : i ∈ s
    · simpa only [u, h, ite_true] using hhigh h b y hy
    · simp only [u, h, ite_false]
      have h1 : 0 ≤ w.level (w.mirror.reflect y) := by
        rw [w.level_flip]
        exact neg_nonneg.mpr hy
      cases b with
      | none => exact hlow h none _ h1
      | some j =>
        rw [flip_some_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hlow h (some k) _ h1, mul_zero]
  refine (S.analytic_gram w hu hp sᶜ s).congr isOpen_Ioi fun r _ => ?_
  have h1 : ∀ i ∈ sᶜ, S.field (flip w (u i)) = S.field (shift z (L i (f i))) := fun i hi => by
    simp only [u, Finset.mem_compl.mp hi, ite_false, flip_flip, v]
  have h2 : ∀ i ∈ s, S.field (shift (r • w.vector) (u i)) =
      S.field (shift z (shift (r • w.vector) (L i (f i)))) := fun i hi => by
    simp only [u, hi, ite_true, v, shift_shift, add_comm]
  simp only [gram]
  rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2,
    S.stationary_mul z _ _ (fun i => (hL i).compact (hf i))
      fun i => ((hL i).compact (hf i)).shift _, form_apply, ← Finset.prod_compl_mul_prod s]
  refine congrArg S.mean (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun i hi => ?_))
  · simp only [moveTests, Finset.mem_compl.mp hi, ite_false]
  · simp only [moveTests, hi, ite_true, (hL i).shift]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
