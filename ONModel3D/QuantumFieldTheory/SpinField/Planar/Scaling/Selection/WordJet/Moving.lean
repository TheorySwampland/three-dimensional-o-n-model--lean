module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Stationary

/-! The moving-to-moving comparison to arbitrary accuracy at a fixed
depth multiple, uniformly along the original filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

open Asymptotics Filter Finset PowerSeries Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {v : ι → Change} {k : ℕ} {B C : ℝ}

/-- One filter of pairs of actual visits. Local raw discrepancies enter
through variation. The two moment tests remain on the respective laws. -/
structure Window (l : Filter ι) (a : ι → ℝ) (v : ι → Change) (k : ℕ) (B C : ℝ) : Prop where
  one : 1 ≤ C
  length : ∀ᶠ s in l, ((v s).legs.card : ℝ) ≤ B * Meet.window a s
  second : ∀ᶠ s in l, (v s).Second k (a s) C
  left : ∀ m d : ℕ, ∀ᶠ s in l, (v s).momentQ k m (a s) (√(a s))⁻¹ d * a s ≤ 1
  right : ∀ d : ℕ, ∀ᶠ s in l, (v s).momentP k d * a s ≤ 1
  variation : ∀ A : ℕ, ∀ᶠ m in atTop,
    (fun s => (v s).variation k m (a s)) =O[l] fun s => a s ^ A

theorem Window.accurate (h : Window l a v k B C) (ha : Meet.PositiveScale l a) (R : ℕ) :
    ∀ᶠ m in atTop,
      (fun s => (v s).actual k - (v s).translated m k) =O[l] fun s => a s ^ R := by
  obtain ⟨b, hb⟩ := length_cost (t := fun s => (v s).origin) ha h.one h.length
  let K := b + 2*(k+R) + 3
  filter_upwards [eventually_ge_atTop K, h.variation (3*K+1)] with m hm hv
  apply IsBigO.of_bound (m+86 : ℝ)
  filter_upwards [hb, h.second, h.left m (6*K), h.right (6*K), h.left m (4*m), h.right (4*k),
      extra_power ha hv, ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < (1/100)^2)]
    with s hl h₂ hq hp hq' hp' he hs hu
  have hs' := Real.sqrt_pos.mpr hs
  have hu' := Real.sqrt_le_iff.mpr ⟨by norm_num, hu⟩
  have hv' : (v s).variation k m (a s) ≤ (√(a s))^(6*K) := by
    rwa [show 6*K = 2*(3*K) by omega, pow_mul, sq_sqrt hs.le]
  have hm' {y : ℝ} (hd : y * a s ≤ 1) : y ≤ ((√(a s))⁻¹)^2 := by
    rwa [inv_pow, sq_sqrt hs.le, ← one_div (a s), le_div_iff₀ hs]
  have h₂' : (v s).Second k (√(a s)^2) C := by rwa [sq_sqrt hs.le]
  have ht := polynomial (R := R) h₂' hs' hu' hl (le_refl K) (hm.trans (Nat.le_succ _))
    (by rw [sq_sqrt hs.le]; exact hv') (hm' hp) (by rw [sq_sqrt hs.le]; exact hm' hq)
    (hm' hp') (by rw [sq_sqrt hs.le]; exact hm' hq')
  rw [sq_sqrt hs.le] at ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact ht

/-- Directional form with the usual finite change-of-origin coefficients
of a moving multilinear series. This is the common-depth comparison at
any fixed order of the new variable. -/
theorem Window.directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Window l a v k B C) (ha : Meet.PositiveScale l a)
    (p : ι → FormalMultilinearSeries ℝ E ℝ) (x y : ι → E)
    (he : ∀ j, ∀ᶠ s in l,
      coeff j (v s).atSource = coeff j (along (p s) (x s) (y s))) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => coeff k (v s).atTarget -
      ((p s).changeOriginSeries k).partialSum (m+1-k) (x s) (fun _ => y s))
      =O[l] fun s => a s ^ R := by
  filter_upwards [h.accurate ha R] with m hm
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards [(eventually_all_finset (range (m+1))).mpr fun j _ => he j] with s hs
  rw [actual_eq, translated_eq, ← along_read, read, read, sum_congr rfl hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change
