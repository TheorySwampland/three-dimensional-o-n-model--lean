module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Sum

/-! # Choosing an observation among independent shifts of the distance layers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter

open Finset StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response response_nonneg ordinary)
open NonGaussian.Bridge.Prediction
open NonGaussian.Threshold (betaChi_pos axial axial_nonneg)
open Current.Lattice.Layer (size size_nonneg shift_sum crossing)

abbrev Shift (N : ℕ) := Fin N → Fin 1000

variable {N : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {p q : Site → Fin 2 → ℝ}

/-- Every contributing word in the box meets the observation if at least
one layer chooses its designated colour. -/
def Hit (Y : Shift N → Finset Site) (R : ℕ) (p q : Site → Fin 2 → ℝ) : Prop :=
  ∀ {Λ : Finset Site} (x y : ↥Λ) (c d : Fin 2), p x.val c ≠ 0 → q y.val d ≠ 0 →
    ∀ w, ordinary (freeGraph betaChi_pos.le Λ) 1 x y w ≠ 0 →
      (∀ u ∈ w, u.val ∈ box R) →
      ∃ k : Shift N, ∀ s, (∃ j, s j = k j) → ∃ u ∈ w, u.val ∈ Y s

theorem choice (hν : IsFreeBoundaryState betaChi ν) {r R : ℕ} (hr : 2 * r ≤ R)
    {Y : Shift N → Finset Site} (hh : Hit Y R p q)
    (hp : ∀ x c, p x c ≠ 0 → x ∈ box r) (hq : ∀ x c, q x c ≠ 0 → x ∈ box r) :
    ∀ᶠ Λ : Finset Site in atTop, ∃ s : Shift N,
      crossing (freeGraph betaChi_pos.le Λ) (observedSites Λ (Y s))
          (fun x => p x.val) (fun x => q x.val) ≤
        (999 / 1000 : ℝ) ^ N * (∑ x : ↥Λ, ∑ y : ↥Λ, size (fun x : ↥Λ => p x.val) x *
          size (fun x : ↥Λ => q x.val) y * response (freeGraph betaChi_pos.le Λ) 1 x y) +
        12 * axial ν R * ((∑ x : ↥Λ, size (fun x : ↥Λ => p x.val) x) *
          ∑ x : ↥Λ, size (fun x : ↥Λ => q x.val) x) := by
  have he := (eventually_all_finset (box r)).mpr fun x hx =>
    (eventually_all_finset (box r)).mpr fun y hy => eventually_all.mpr fun e : Side =>
      eventually_face (o := 0) (x := x) (y := y) hν (by rwa [sub_zero]) (by rwa [sub_zero]) hr e
  filter_upwards [he] with Λ hΛ
  let g := freeGraph betaChi_pos.le Λ
  let P := size (fun x : ↥Λ => p x.val)
  let Q := size (fun x : ↥Λ => q x.val)
  let Z (s : Shift N) := observedSites Λ (Y s)
  have hP (x : ↥Λ) : 0 ≤ P x := size_nonneg _ x
  have hQ (x : ↥Λ) : 0 ≤ Q x := size_nonneg _ x
  have hax := axial_nonneg hν R
  have hne {f : ↥Λ → Fin 2 → ℝ} {x : ↥Λ} (h : size f x ≠ 0) : ∃ c, f x c ≠ 0 := by
    by_contra! hn
    exact h (sum_eq_zero fun c _ => by rw [hn c, abs_zero])
  have hs (x y : ↥Λ) (hx : P x ≠ 0) (hy : Q y ≠ 0) :
      (∑ s : Shift N, (misses g (Z s) x y).toReal) ≤
        (999 : ℝ) ^ N * response g 1 x y + (1000 : ℝ) ^ N * (12 * axial ν R) := by
    obtain ⟨c, hc⟩ := hne hx
    obtain ⟨d, hd⟩ := hne hy
    have hx₁ := hp _ c hc
    have hy₁ := hq _ d hd
    have hxR : x.val ∈ box R := by
      rw [Pressure.box_mem_iff] at hx₁ ⊢
      exact fun i => by have := hx₁ i; omega
    have hm := shift_sum (Λ := Λ) (a := x) (b := y) (fun s : Shift N => Y s) hxR
      fun w hw hb => hh x y c d hc hd w hw hb
    have hf : (∑ e : Side, through g (observedSites Λ (face 0 R e)) x y) ≤
        ENNReal.ofReal (12 * axial ν R) := by
      refine (sum_le_sum fun e _ => hΛ _ hx₁ _ hy₁ e x y rfl rfl).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg zero_le_two hax]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sum_const, card_univ, show Fintype.card Side = 6 by decide, nsmul_eq_mul]
      norm_num
      linarith
    have hc₁ : Fintype.card (Fin 1000) = 1000 := by simp
    rw [hc₁] at hm
    have h₀ := response_nonneg g 1 x y
    have hm' : (∑ s : Shift N, misses g (Z s) x y) ≤
        ENNReal.ofReal ((999 : ℝ) ^ N * response g 1 x y + (1000 : ℝ) ^ N * (12 * axial ν R)) := by
      refine hm.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      refine add_le_add (mul_le_mul' (le_of_eq ?_) le_rfl) (mul_le_mul' (le_of_eq ?_) hf)
      · rw [← ENNReal.ofReal_natCast]
        norm_num
      · rw [← ENNReal.ofReal_natCast]
        norm_num
    rw [← ENNReal.toReal_sum fun s _ => (finite g (Z s) x y).2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let B := (999 / 1000 : ℝ) ^ N * (∑ x, ∑ y, P x * Q y * response g 1 x y) +
    12 * axial ν R * ((∑ x, P x) * ∑ x, Q x)
  have hsum : (∑ s : Shift N, crossing g (Z s) (fun x => p x.val) (fun x => q x.val)) ≤
      ∑ _s : Shift N, B := by
    unfold crossing
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset (Shift N))) (t := (univ : Finset ↥Λ))]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.card_fin]
    have hB : ((1000 ^ N : ℕ) : ℝ) * B = ∑ x, ∑ y, P x * Q y *
        ((999 : ℝ) ^ N * response g 1 x y + (1000 : ℝ) ^ N * (12 * axial ν R)) := by
      have h₁ : ((1000 ^ N : ℕ) : ℝ) * (999 / 1000 : ℝ) ^ N = 999 ^ N := by
        rw [Nat.cast_pow, ← mul_pow]
        norm_num
      simp only [B, mul_add, sum_add_distrib]
      rw [← mul_assoc, h₁, sum_mul_sum]
      simp only [mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
        (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by push_cast; ring)
    rw [hB]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    by_cases hx : P x = 0
    · change P x * Q y * _ ≤ _
      rw [hx, zero_mul, zero_mul, zero_mul]
    by_cases hy : Q y = 0
    · change P x * Q y * _ ≤ _
      rw [hy, mul_zero, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hs x y hx hy) (mul_nonneg (hP x) (hQ y))
  obtain ⟨s, _, h⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨s, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
