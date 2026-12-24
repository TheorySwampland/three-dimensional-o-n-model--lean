module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Normalization
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Copy
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Graph

/-! The pressure increase of the constant table is at most the increase of the
alternating table on the skew quotient, up to a surface term,
uniform-phase-diagram/center/frequency.md, sections 1 and 3, and
continuity/fold-spectrum.md (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem twisted_re_pos {T : Type} [AddCommGroup T] [Fintype T] (h : i ≠ j) (hβ : 0 ≤ β)
    (p : Site →+ T) (a : T × Fin 3 → ℝ) : 0 < (twisted β p i j a).re := by
  have hp := Cylinder.twisted_pos (N := N) h (Prod.fst : T × Fin 3 → T) (target p)
    (J := fun _ => β) (fun _ => hβ) a
  have he : LayerBridge.Capacity.exchange (N := N) Prod.fst (target p) (fun _ => β) =
      action β p := by
    funext σ
    simp only [LayerBridge.Capacity.exchange, action, torusEnergy, target, Fintype.sum_prod_type,
      Finset.mul_sum]
  simpa only [Cylinder.twisted, Cylinder.total_eq, he, twisted, exponent_eq] using hp

theorem partition_action_pos {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) :
    0 < partition (action (N := N) β p) :=
  LeeYang.partition_pos (continuous_const.mul (continuous_torusEnergy N p))

/-- The comparison at finite size. The skew quotient has the same number of
sites as the prism. -/
theorem torusGain_uniform_le (h : i ≠ j) (hβ : 0 ≤ β) {n s M K L L' : ℕ} [NeZero n] [NeZero s]
    [NeZero M] (hM : M = 2 * s) (hK : 0 < K) (hs : K ∣ s) (hn : M ∣ n) (hL : 2 * L ∣ M)
    (hL' : 2 * L' ∣ M) (t : ℝ) :
    torusGain β (prismMap n M) i j (fun e => t * uniform e) ≤
      torusGain β (skewMap n s M) i j
        (fun e => t * descend (skewMap n s M) (alternating L L' K) e) + β * (4 * (n * M)) := by
  have hp : partition (action (N := N) β (skewMap n s M)) ≤
      Real.exp (β * (4 * (n * M))) * partition (action (N := N) β (prismMap n M)) := by
    subst hM
    have := partition_skew_le (N := N) hβ hn
    push_cast at this ⊢
    exact this
  have hz := twisted_re_pos (N := N) h hβ (prismMap n M) (fun e => t * uniform e)
  have hle : (twisted β (prismMap n M) i j (fun e => t * uniform e)).re ≤
      (twisted β (skewMap n s M) i j
        (fun e => t * descend (skewMap n s M) (alternating L L' K) e)).re := by
    obtain ⟨m, hm⟩ := hs
    obtain rfl : s = m * K := by rw [hm, mul_comm]
    obtain rfl : M = 2 * m * K := by rw [hM]; ring
    exact (Complex.re_le_norm _).trans (norm_uniform_le_skew hβ i j hK hn hL hL' t)
  have h₁ := partition_action_pos (N := N) β (prismMap n M)
  have h₂ := partition_action_pos (N := N) β (skewMap n s M)
  rw [torusGain_eq, torusGain_eq, Real.log_div hz.ne' h₁.ne',
    Real.log_div (hz.trans_le hle).ne' h₂.ne']
  have h₃ := Real.log_le_log hz hle
  have h₄ := Real.log_le_log h₂ hp
  rw [Real.log_mul (Real.exp_pos _).ne' h₁.ne', Real.log_exp] at h₄
  linarith only [h₃, h₄]

theorem card_skew (n s M : ℕ) [NeZero n] [NeZero s] [NeZero M] (hM : M = 2 * s) :
    (Fintype.card (ZMod s × ZMod (2 * n) × ZMod M) : ℝ) = n * M^2 := by
  subst hM
  simp only [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The normalized comparison. -/
theorem prismGain_le (h : i ≠ j) (hβ : 0 ≤ β) {n s M K L L' : ℕ} [NeZero n] [NeZero s]
    [NeZero M] (hM : M = 2 * s) (hK : 0 < K) (hs : K ∣ s) (hn : M ∣ n) (hL : 2 * L ∣ M)
    (hL' : 2 * L' ∣ M) (t : ℝ) :
    prismGain β i j n M t ≤
      2 * torusGain β (skewMap n s M) i j
        (fun e => t * descend (skewMap n s M) (alternating L L' K) e) /
          (t^2 * Fintype.card (ZMod s × ZMod (2 * n) × ZMod M)) + 8 * β / (t^2 * M) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [prismGain]
  have hg := torusGain_uniform_le h hβ hM hK hs hn hL hL' t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have ht0 : 0 < t^2 := by positivity
  rw [card_skew n s M hM, prismGain]
  have he : 8 * β / (t^2 * M) = 2 * (β * (4 * (n * M))) / (t^2 * (n * M^2)) := by
    field_simp
    ring
  rw [he, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg two_pos.le) (by positivity)

/-- The comparison along the skew coverings. -/
theorem covering_prismGain_le (h : i ≠ j) (hβ : 0 ≤ β) {K L L' : ℕ} (hK : 0 < K) (hL : 0 < L)
    (hL' : 0 < L') (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hkm : ∀ᶠ k in atTop, k ≤ m k)
    (t : ℝ) : ∀ᶠ k in atTop,
      prismGain β i j (side (m k)) (side k) t ≤
        2 * torusGain β ((skewCovering m hm).map k) i j
          (fun e => t * descend ((skewCovering m hm).map k) (alternating L L' K) e) /
            (t^2 * Fintype.card ((skewCovering m hm).Cell k)) + 8 * β / (t^2 * side k) := by
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop L, eventually_ge_atTop L', hkm]
    with k h₁ h₂ h₃ h₄
  exact prismGain_le h hβ rfl hK (Nat.dvd_factorial hK h₁)
    (Nat.mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial h₄))
    (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hL h₂))
    (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hL' h₃)) t

/-- The surface term vanishes for large cross-sections. -/
theorem tendsto_surface (β t : ℝ) :
    Tendsto (fun k : ℕ => 8 * β / (t^2 * side k)) atTop (𝓝 0) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hs : Tendsto (fun k : ℕ => (side k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k =>
      (Nat.self_le_factorial k).trans (Nat.le_mul_of_pos_left _ two_pos)) tendsto_id)
  exact (hs.const_mul_atTop (by positivity : 0 < t^2)).const_div_atTop _

/-- A property which holds eventually along every skew covering holds for all
long prisms over all large cross-sections. -/
theorem eventually_of_covering {P : ℕ → ℕ → Prop}
    (h : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ k, k ≤ m k) → ∀ᶠ k in atTop, P k (m k)) :
    ∀ᶠ k in atTop, ∀ᶠ m in atTop, P k m := by
  classical
  by_contra hn
  have hf : ∃ᶠ k in atTop, ∃ m ≥ k, ¬P k m := by
    refine (not_eventually.mp hn).mono fun k hk => ?_
    obtain ⟨m, hm, hp⟩ := (frequently_atTop.mp (not_eventually.mp hk)) k
    exact ⟨m, hm, hp⟩
  let m (k : ℕ) : ℕ := if hk : ∃ m ≥ k, ¬P k m then hk.choose else k
  have hkm (k : ℕ) : k ≤ m k := by
    unfold m
    split_ifs with hk
    · exact hk.choose_spec.1
    · exact le_rfl
  obtain ⟨k, hk, hp⟩ := (hf.and_eventually (h m (tendsto_atTop_mono hkm tendsto_id) hkm)).exists
  have he : m k = hk.choose := dite_eq_left hk
  rw [he] at hp
  exact hk.choose_spec.2 hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
