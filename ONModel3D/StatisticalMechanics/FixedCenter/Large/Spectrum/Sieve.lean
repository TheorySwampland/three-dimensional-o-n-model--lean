module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A large sieve bound for separated frequencies. It counts the frequencies
of the folded tables which fall within the resolution of a cube,
center/frequency.md, lines 34–62, and center/predict.md, lines 56–74. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open scoped ComplexConjugate

/-- The unit complex number with the given angle. -/
def phase (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)

theorem phase_add (φ ψ : ℝ) : phase (φ + ψ) = phase φ * phase ψ := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem conj_phase (φ : ℝ) : conj (phase φ) = phase (-φ) := by
  rw [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,phase]
  congr 1
  push_cast
  ring

theorem phase_zero : phase 0 = 1 := by rw [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem norm_phase (φ : ℝ) : ‖phase φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem phase_nat (n : ℕ) (φ : ℝ) : phase (n * φ) = phase φ ^ n := by
  rw [phase,phase,← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem norm_one_sub_phase {φ : ℝ} (h : |φ| ≤ Real.pi) : 2 * |φ| / Real.pi ≤ ‖1 - phase φ‖ := by
  have h1 : ‖1 - phase φ‖ = 2 * |Real.sin (φ/2)| := by
    rw [norm_sub_rev,phase,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      abs_mul,abs_two]
  have h2 : 2 / Real.pi * |φ/2| ≤ |Real.sin (φ/2)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_div,abs_two]; linarith)
  rw [h1]
  rw [abs_div,abs_two] at h2
  have h3 : 2 * |φ| / Real.pi = 2 * (2 / Real.pi * (|φ| / 2)) := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 two_pos.le

/-- The geometric sum of a phase. -/
def ramp (H : ℕ) (φ : ℝ) : ℂ := ∑ k ∈ Finset.range H, phase φ ^ k

theorem norm_ramp_le (H : ℕ) (φ : ℝ) : ‖ramp H φ‖ ≤ H := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_phase]

theorem norm_ramp_le_inv (H : ℕ) {φ : ℝ} (h0 : φ ≠ 0) (h : |φ| ≤ Real.pi) :
    ‖ramp H φ‖ ≤ Real.pi / |φ| := by
  have hp := Real.pi_pos
  have ha : 0 < |φ| := abs_pos.mpr h0
  have h1 : ‖ramp H φ‖ * ‖1 - phase φ‖ ≤ 2 := by
    rw [← norm_mul,ramp,geom_sum_mul_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow,norm_phase,one_pow]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left (norm_one_sub_phase h) (norm_nonneg (ramp H φ))
  have h3 : ‖ramp H φ‖ * (2 * |φ| / Real.pi) ≤ 2 := h2.trans h1
  rw [le_div_iff₀ ha]
  have h4 : ‖ramp H φ‖ * (2 * |φ| / Real.pi) = 2 * (‖ramp H φ‖ * |φ|) / Real.pi := by ring
  rw [h4,div_le_iff₀ hp] at h3
  linarith only [h3]

/-- The sum of inverse squared distances to the other elements of a finite set. -/
theorem sum_inv_sq_le (R : Finset ℕ) (r : ℕ) :
    ∑ s ∈ R.erase r, (((r : ℝ) - s)^2)⁻¹ ≤ 4 := by
  classical
  obtain ⟨n,hn⟩ := R.bddAbove
  let M := n + r + 1
  let S := (R.erase r).filter fun s => s < r
  let S' := (R.erase r).filter fun s => ¬s < r
  have h1 : ∑ s ∈ S, (((r : ℝ) - s)^2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 M
    rw [Nat.cast_zero,zero_add,div_one] at h
    refine le_trans ?_ h
    have hi : Set.InjOn (fun s : ℕ => r - s) (S : Set ℕ) := fun a ha b hb hab => by
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have h3 : r - a = r - b := hab
      omega
    have he : ∑ s ∈ S, (((r : ℝ) - s)^2)⁻¹ =
        ∑ k ∈ S.image (fun s => r - s), ((k : ℝ)^2)⁻¹ := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Nat.cast_sub (Finset.mem_filter.mp hs).2.le]
    rw [he]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
    have h1 := (Finset.mem_filter.mp hs).2
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  have h2 : ∑ s ∈ S', (((r : ℝ) - s)^2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 M
    rw [Nat.cast_zero,zero_add,div_one] at h
    refine le_trans ?_ h
    have hm {s : ℕ} (hs : s ∈ S') : r < s ∧ s ≤ n := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hs
      obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h1
      exact ⟨by omega,hn h4⟩
    have hi : Set.InjOn (fun s : ℕ => s - r) (S' : Set ℕ) := fun a ha b hb hab => by
      have h1 := (hm ha).1
      have h2 := (hm hb).1
      have h3 : a - r = b - r := hab
      omega
    have he : ∑ s ∈ S', (((r : ℝ) - s)^2)⁻¹ =
        ∑ k ∈ S'.image (fun s => s - r), ((k : ℝ)^2)⁻¹ := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Nat.cast_sub (hm hs).1.le,← neg_sub,neg_sq]
    rw [he]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
    have h1 := hm hs
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  have h := Finset.sum_filter_add_sum_filter_not (R.erase r) (fun s => s < r)
    fun s => (((r : ℝ) - s)^2)⁻¹
  rw [← h]
  exact (add_le_add h1 h2).trans_eq (by norm_num)

variable {R : Finset ℕ} {θ : ℕ → ℝ} {δ : ℝ}

/-- The dual inequality on a square of translations. -/
theorem dual_sieve (hδ : 0 < δ) (hgap : ∀ r ∈ R, ∀ s ∈ R, δ * |(r:ℝ) - s| ≤ |θ r - θ s|)
    (hθ : ∀ r ∈ R, ∀ s ∈ R, |θ r - θ s| ≤ Real.pi) (b : ℕ → ℂ) (a : ℤ) (H : ℕ) :
    ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
      ‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 ≤
        (H^2 + 4 * (Real.pi / δ)^2) * ∑ r ∈ R, ‖b r‖^2 := by
  classical
  let K (r s : ℕ) : ℝ := ‖ramp H (θ r - θ s)‖^2
  have hsym (r s : ℕ) : K r s = K s r := by
    have h : ramp H (θ s - θ r) = conj (ramp H (θ r - θ s)) := by
      simp only [ramp,map_sum,map_pow,conj_phase,neg_sub]
    simp only [K,h,Complex.norm_conj]
  have he : ((∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
      ‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, b r * conj (b s) * phase (a * (θ r - θ s)) *
          (ramp H (θ r - θ s) * conj (ramp H (θ r - θ s))) := by
    have h1 (k l : ℕ) : ((‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, (b r * conj (b s) * phase (a * (θ r - θ s))) *
          (phase (θ r - θ s) ^ k * conj (phase (θ r - θ s) ^ l)) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul,conj_phase,map_pow,conj_phase,← phase_nat,← phase_nat]
      have h2 : phase ((a + k - l) * θ r) * phase (-((a + k - l) * θ s)) =
          phase (a * (θ r - θ s)) * (phase (k * (θ r - θ s)) * phase (l * -(θ r - θ s))) := by
        rw [← phase_add,← phase_add,← phase_add]
        congr 1
        ring
      linear_combination b r * conj (b s) * h2
    simp only [Complex.ofReal_sum,h1]
    calc
      _ = ∑ k ∈ Finset.range H, ∑ r ∈ R, ∑ s ∈ R, ∑ l ∈ Finset.range H,
          (b r * conj (b s) * phase (a * (θ r - θ s))) *
            (phase (θ r - θ s) ^ k * conj (phase (θ r - θ s) ^ l)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ R, ∑ s ∈ R, ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
          (b r * conj (b s) * phase (a * (θ r - θ s))) *
            (phase (θ r - θ s) ^ k * conj (phase (θ r - θ s) ^ l)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [ramp,map_sum,Finset.sum_mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hr (r : ℕ) (hrR : r ∈ R) : ∑ s ∈ R, K r s ≤ H^2 + 4 * (Real.pi / δ)^2 := by
    rw [← Finset.add_sum_erase _ _ hrR]
    have h1 : K r r ≤ H^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_ramp_le _ _) 2
    have h2 : ∑ s ∈ R.erase r, K r s ≤ ∑ s ∈ R.erase r, (Real.pi / δ)^2 * (((r:ℝ) - s)^2)⁻¹ := by
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
      have h3 : 0 < |(r:ℝ) - s| :=
        abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm))
      have h4 := hgap r hrR s hsR
      have h5 : 0 < |θ r - θ s| := (mul_pos hδ h3).trans_le h4
      have h6 := norm_ramp_le_inv H (abs_pos.mp h5) (hθ r hrR s hsR)
      have h7 : Real.pi / |θ r - θ s| ≤ Real.pi / (δ * |(r:ℝ) - s|) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hδ h3) h4
      refine (pow_le_pow_left₀ (norm_nonneg _) (h6.trans h7) 2).trans_eq ?_
      rw [← sq_abs ((r:ℝ) - s)]
      field_simp
    rw [← Finset.mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left (sum_inv_sq_le R r) (sq_nonneg (Real.pi / δ))
    linarith only [h1,h2,h3]
  have hn : ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
      ‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 ≤
        ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * K r s := by
    have h0 : (0:ℝ) ≤ ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
        ‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← abs_of_nonneg h0,← Real.norm_eq_abs,← Complex.norm_real,he]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ => ?_))
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_phase,
      mul_one]
    ring
  have hs : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * K r s ≤ ∑ r ∈ R, ‖b r‖^2 * ∑ s ∈ R, K r s := by
    have h1 : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * K r s ≤
        ∑ r ∈ R, ∑ s ∈ R, (‖b r‖^2 * K r s + ‖b s‖^2 * K r s) / 2 :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => by
        have hK : 0 ≤ K r s := sq_nonneg _
        nlinarith [mul_nonneg (sq_nonneg (‖b r‖ - ‖b s‖)) hK]
    have h2 : ∑ r ∈ R, ∑ s ∈ R, ‖b s‖^2 * K r s = ∑ r ∈ R, ∑ s ∈ R, ‖b r‖^2 * K r s := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hsym]
    refine h1.trans_eq ?_
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    rw [h2]
    simp only [Finset.mul_sum]
    ring
  refine (hn.trans hs).trans ?_
  rw [mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun r hrR => mul_le_mul_of_nonneg_left (hr r hrR) (sq_nonneg _)

/-- The transform of a function on an interval at separated frequencies. -/
theorem sieve (hδ : 0 < δ) (hgap : ∀ r ∈ R, ∀ s ∈ R, δ * |(r:ℝ) - s| ≤ |θ r - θ s|)
    (hθ : ∀ r ∈ R, ∀ s ∈ R, |θ r - θ s| ≤ Real.pi) (V : ℤ → ℂ) (a : ℤ) (w : ℕ) :
    ∑ r ∈ R, ‖∑ y ∈ Finset.Ico a (a+w), V y * phase (y * θ r)‖^2 ≤
      84 * (2 * w + 1 / δ + 2) * ∑ y ∈ Finset.Ico a (a+w), ‖V y‖^2 := by
  classical
  let I := Finset.Ico a (a+w)
  let A (r : ℕ) : ℂ := ∑ y ∈ I, V y * phase (y * θ r)
  let S := ∑ r ∈ R, ‖A r‖^2
  let E := ∑ y ∈ I, ‖V y‖^2
  let b (r : ℕ) : ℂ := conj (A r)
  let B (y : ℤ) : ℂ := ∑ r ∈ R, b r * phase (y * θ r)
  let H : ℕ := 2 * w + ⌈1 / δ⌉₊ + 1
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 < 1 / δ := one_div_pos.mpr hδ
  have hH1 : 1 / δ ≤ H := by
    have h := Nat.le_ceil (1 / δ)
    push_cast [H]
    linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w]
  have hH2 : (H:ℝ) ≤ 2 * w + 1 / δ + 2 := by
    have h := Nat.ceil_lt_add_one hd.le
    push_cast [H]
    linarith
  have hH0 : (0:ℝ) < H := hd.trans_le hH1
  have hsw : (S : ℂ) = ∑ y ∈ I, V y * B y := by
    have h1 (r : ℕ) : ((‖A r‖^2 : ℝ) : ℂ) = ∑ y ∈ I, V y * (b r * phase (y * θ r)) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [S,Complex.ofReal_sum,h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  have hcs : S^2 ≤ E * ∑ y ∈ I, ‖B y‖^2 := by
    have h1 : S ≤ ∑ y ∈ I, ‖V y‖ * ‖B y‖ := by
      rw [← abs_of_nonneg hS,← Real.norm_eq_abs,← Complex.norm_real,hsw]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _)
    exact (pow_le_pow_left₀ hS h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hdual := dual_sieve hδ hgap hθ b a H
  have hb : ∑ r ∈ R, ‖b r‖^2 = S :=
    Finset.sum_congr rfl fun r _ => by simp only [b,Complex.norm_conj]
  rw [hb] at hdual
  have hcount : ((w + ⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) * ∑ y ∈ I, ‖B y‖^2 ≤
      ∑ k ∈ Finset.range H, ∑ l ∈ Finset.range H,
        ‖∑ r ∈ R, b r * phase ((a + k - l) * θ r)‖^2 := by
    let g (z : ℕ × ℕ) : ℝ := ‖∑ r ∈ R, b r * phase ((a + z.1 - z.2) * θ r)‖^2
    let D := Finset.range (w + ⌈1 / δ⌉₊ + 1) ×ˢ I
    let φ (z : ℕ × ℤ) : ℕ × ℕ := (z.1 + (z.2 - a).toNat,z.1)
    have hm {z : ℕ × ℤ} (hz : z ∈ D) : z.1 < w + ⌈1 / δ⌉₊ + 1 ∧ a ≤ z.2 ∧ z.2 < a + w := by
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hz
      exact ⟨Finset.mem_range.mp h1,Finset.mem_Ico.mp h2⟩
    have hi : Set.InjOn φ (D : Set (ℕ × ℤ)) := fun x hx y hy hxy => by
      have h1 := hm hx
      have h2 := hm hy
      have h3 : x.1 = y.1 := congrArg Prod.snd hxy
      have h4 : x.1 + (x.2 - a).toNat = y.1 + (y.2 - a).toNat := congrArg Prod.fst hxy
      exact Prod.ext h3 (by omega)
    have h1 : ∑ z ∈ D, ‖B z.2‖^2 = ∑ z ∈ D.image φ, g z := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun z hz => ?_
      have h2 := hm hz
      have h3 : (((z.2 - a).toNat : ℕ) : ℝ) = z.2 - a := by
        have h4 : (((z.2 - a).toNat : ℕ) : ℤ) = z.2 - a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) h4
      simp only [B,g,φ]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 2
      rw [Nat.cast_add,h3]
      ring
    have h2 : D.image φ ⊆ Finset.range H ×ˢ Finset.range H := fun z hz => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      have h3 := hm hu
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simp only [φ,H]; omega),
        Finset.mem_range.mpr (by simp only [φ,H]; omega)⟩
    have h3 : ∑ z ∈ D, ‖B z.2‖^2 = ((w + ⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) * ∑ y ∈ I, ‖B y‖^2 := by
      rw [Finset.sum_product]
      change ∑ _x ∈ Finset.range (w + ⌈1 / δ⌉₊ + 1), ∑ y ∈ I, ‖B y‖^2 = _
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [← h3,h1,← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => sq_nonneg _
  have hhalf : (H:ℝ) / 2 ≤ ((w + ⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast [H]
    linarith [show (0:ℝ) ≤ ⌈1 / δ⌉₊ from Nat.cast_nonneg _]
  have hB : 0 ≤ ∑ y ∈ I, ‖B y‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpi : (Real.pi / δ)^2 ≤ 10.25 * H^2 := by
    have h1 : Real.pi / δ ≤ 3.2 * H := by
      have h2 : Real.pi / δ = Real.pi * (1 / δ) := by ring
      rw [h2]
      exact mul_le_mul (Real.pi_lt_d2.le.trans (by norm_num)) hH1 hd.le (by norm_num)
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    nlinarith
  have hfinal : (H:ℝ) / 2 * ∑ y ∈ I, ‖B y‖^2 ≤ 42 * H^2 * S := by
    refine ((mul_le_mul_of_nonneg_right hhalf hB).trans (hcount.trans hdual)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hS
    linarith only [hpi]
  have hB2 : ∑ y ∈ I, ‖B y‖^2 ≤ 84 * H * S := by
    have h1 : (H:ℝ) / 2 * ∑ y ∈ I, ‖B y‖^2 ≤ (H:ℝ) / 2 * (84 * H * S) := by linarith only [hfinal]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hS2 : S * S ≤ (84 * H * E) * S := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hB2 hE)
    linarith only [h1]
  have hSH : S ≤ 84 * H * E := by
    rcases hS.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right hS2 h0
  refine hSH.trans (mul_le_mul_of_nonneg_right ?_ hE)
  linarith only [hH2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
