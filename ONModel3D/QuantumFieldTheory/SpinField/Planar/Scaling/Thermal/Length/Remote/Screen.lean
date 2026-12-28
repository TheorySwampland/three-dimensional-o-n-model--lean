module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Regular

@[expose] public section
/-! A paid entrance and a sparse set of ordinary endpoints force
superlinear growth of the box sum in a violating volume. No
division by a source response or a path mass is necessary. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open NonGaussian (betaChi)
open Weak (level level_sq level_pos)
open Current.Twist.Row.Jump (tile_size)
open scoped ENNReal

variable {β δ C K U B F f P : ℝ} {s t : ℕ}

theorem force (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hU : 0 < U) (hB : 0 ≤ B) (hF : 0 ≤ F) (hf : 0 ≤ f)
    (hbad : K * F * f < P * level β s ^ 2)
    (hpay : ((s:ℝ)/t * (t:ℝ)^3 / U) * P ≤
      C*K*f / level β t ^ 2 * (B * ((t:ℝ)/s)^δ / U * ((box (3*s)).card * F))) :
    X β t ≤ 343*C*B * ((t:ℝ)/s)^(1+δ) * X β s := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hL := level_pos hb ht
  have hX := positive hb t
  have hD : ((box (3*s)).card:ℝ) * level β s ^ 2 ≤ 343 * X β s := by
    refine (mul_le_mul_of_nonneg_right (tile_size hs).2 (sq_nonneg _)).trans_eq ?_
    rw [level_sq hb]
    field_simp
  by_contra! h
  have hl := mul_lt_mul_of_pos_left hbad (show 0 < (s:ℝ)/t * (t:ℝ)^3 / U by positivity)
  apply hl.not_ge
  rw [← mul_assoc _ P]
  refine (mul_le_mul_of_nonneg_right hpay (sq_nonneg _)).trans ?_
  calc
    _ = (C*K*f / level β t ^ 2 * B * ((t:ℝ)/s)^δ / U * F) *
        (((box (3*s)).card:ℝ) * level β s ^ 2) := by ring
    _ ≤ (C*K*f / level β t ^ 2 * B * ((t:ℝ)/s)^δ / U * F) * (343 * X β s) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ((s:ℝ)/t / U / level β t ^ 2 * (K*F*f)) *
        (343*C*B * ((t:ℝ)/s)^(1+δ) * X β s) := by
      rw [Real.rpow_add (by positivity),Real.rpow_one]
      field_simp
    _ ≤ ((s:ℝ)/t / U / level β t ^ 2 * (K*F*f)) * X β t :=
      mul_le_mul_of_nonneg_left h.le (by positivity)
    _ = _ := by rw [level_sq hb]; field_simp

theorem paid {Y R : ℝ≥0∞} (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hU : 0 < U) (hB : 0 ≤ B) (hF : 0 ≤ F) (hf : 0 ≤ f)
    (hbad : K * F * f < Y.toReal * level β s ^ 2)
    (hpay : ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / U) * Y ≤
      ENNReal.ofReal (C*K*f / level β t ^ 2) * R)
    (hr : R ≤ ENNReal.ofReal (B * ((t:ℝ)/s)^δ / U * ((box (3*s)).card * F))) :
    X β t ≤ 343*C*B * ((t:ℝ)/s)^(1+δ) * X β s := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  refine force hb ht hs hC hK hU hB hF hf hbad ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans
    (hpay.trans (mul_le_mul_right hr _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-! A screen is needed only on a field path that actually violates
the large-radius test. Its supply is measured on crossing words,
while its expense is a sum over ordinary endpoints. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open Arrival (place)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response response_nonneg)
open Weak (ghost level reach target)
open Current.Twist.Row.Jump (mean)
open Ring.Patch (oneRoot)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {S : Finset I}
    {N s t l : ℕ} {π : ↥(box N) → I} {β K C B δ : ℝ}

def Estimate (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I) (S : Finset I)
    (β K B δ : ℝ) (l s t : ℕ) : Prop :=
  ∀ w p, Frame G π S p w (l*s) → ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 →
    Linear.Clear (q ∘ π) w (l*s) → ∀ x, p x ∉ box (l*s) →
    ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ f : ℝ, 0 < f → f ≤ level β s * Real.sqrt v →
    let W := ghost G S hh
    let Q := Source.table q v
    let P := π ∘ place N w
    let Y := mean G q P (box (3*s)) x
    (∀ i, p i ∈ box (3*s) → response W Q (some i) none ≤ f) →
    K * Y * f < (reach W Q (some x) none (target p 0 s)).toReal * level β s ^ 2 →
    ∃ U > (0:ℝ), ∃ a : Plan p s t (l+2),
      a.Supply W Q x (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / U)) ∧
      a.expense W Q x P ≤ ENNReal.ofReal (B * ((t:ℝ)/s)^δ / U * ((box (3*s)).card * Y))

structure Family (hb : 0 ≤ β) (K B δ : ℝ) (N l s t : ℕ) : Prop where
  ordinary : ∀ S, Estimate (freeGraph hb (box N)) id S β K B δ l s t
  identified : ∀ R : Finset ↥(box N), R.Nontrivial → ∀ S,
    Estimate (Ring.identify (freeGraph hb (box N)) (oneRoot R)) (oneRoot R) S β K B δ l s t

theorem Estimate.force (h : Estimate G π S β K B δ l s t)
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hl : 4 ≤ l)
    (hs : (l+2)*t ≤ s) (hsl : slidingConstant * t ≤ s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (he : Test G π S β (C*K) l t) (hn : ¬ Test G π S β K l s) :
    X β t ≤ 343*C*B * ((t:ℝ)/s)^(1+δ) * X β s := by
  by_contra hX
  apply hn
  intro w p hp q hq hQ hc x hx u hu v hv hv' f hf hf' hcap
  by_contra! hy
  have h₀ : Source.physical (fun i => p i ∈ box s) = target p 0 s := by
    funext i
    cases i <;> simp [Source.physical,target]
  rw [h₀] at hy
  obtain ⟨U,hU,a,ha,hcost⟩ := h w p hp q hq hQ hc x hx u hu v hv hv' f hf hf' hcap hy
  have h₁ : t ≤ s := (Nat.le_mul_of_pos_left _ (by omega : 0 < l+2)).trans hs
  have h₂ := Nat.mul_le_mul_right s hl
  have hq' : Source.table q v ≤ 1 := by
    rintro (_|i)
    · exact hv'
    exact hQ i
  have hc' : Linear.Clear (q ∘ π) w (4*s) := by
    have hh := hc.shift (u := 0) (r := 4*s)
      (by rw [norm_zero,zero_add]; exact Nat.cast_le.mpr h₂)
    rwa [add_zero] at hh
  have hL : level β s ≤ level β t := by
    simpa using Weak.level_slide (H := 1) hb ht h₁ (by simpa using hsl)
  have hpay := a.pay (q := Source.table q v) he hb ht (mul_nonneg hC hK)
    (by omega) (by omega) hs (hp.restrict h₂) (Source.table_nonneg hq hv.le)
    hq' hv hc' hf (hf'.trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)))
    hcap x (fun hm => hx (Cut.box_subset (by omega : 3*s ≤ l*s) hm)) ha
  exact hX (paid hb ht (ht.trans h₁) hC hK hU hB
    (div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _))
    hf.le hy hpay hcost)

theorem Family.force {hb : 0 ≤ β} (h : Family hb K B δ N l s t)
    (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hl : 4 ≤ l)
    (hs : (l+2)*t ≤ s) (hsl : slidingConstant * t ≤ s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (he : Uniform hb (C*K) N l t) (hn : ¬ Uniform hb K N l s) :
    X β t ≤ 343*C*B * ((t:ℝ)/s)^(1+δ) * X β s := by
  by_contra hX
  apply hn
  constructor
  · intro S
    by_contra hh
    exact hX ((h.ordinary S).force hβ ht hl hs hsl hC hK hB (he.ordinary S) hh)
  · intro R hR S
    by_contra hh
    exact hX ((h.identified R hR S).force hβ ht hl hs hsl hC hK hB (he.identified R hR S) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-! Superlinear susceptibility history for the very same failed
field tests as in the peak induction. Only smaller radii separated
by a fixed factor enter the screen. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical Filter
open NonGaussian.Charge (Regular)

variable {β : Band} {K C B δ : ℝ} {D l i : ℕ}

theorem Violation.regular_of_screen (h : Violation β K C l i) (hl : 4 ≤ l)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hD : l+2 ≤ D) (hs : slidingConstant ≤ D)
    (hp : ∀ j < i, D * 2^j ≤ 2^i → ∀ᶠ N in atTop,
      Screen.Family (in_band β.property).1.le K B δ N l (2^i) (2^j)) :
    Regular (X β) (1+δ)
      (max ((D:ℝ)^(1+δ)) (4 * slidingConstant * (343*C*B))) (2^i) := by
  have hb := in_band β.property
  refine Screen.regular hb (by positivity) (by omega : 2 ≤ D) ?_
  intro j hj hh
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  obtain ⟨_,⟨hf,hpast⟩,hg⟩ := (h.frequent.and_eventually (hp j hj hh)).exists
  have hu : slidingConstant * (↑(2^j:ℕ):ℝ) ≤ ↑(2^i:ℕ) :=
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (by exact_mod_cast hh)
  exact hg.force hb ht hl ((Nat.mul_le_mul_right _ hD).trans hh)
    hu hC hK hB (hpast j hj) hf

theorem history (hl : 4 ≤ l) (hC : 0 ≤ C) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hD : l+2 ≤ D) (hs : slidingConstant ≤ D) {K₀ : ℝ} (hK : 0 ≤ K₀)
    (hp : ∀ β : Band, ∀ i K, K₀ ≤ K → Violation β K C l i →
      ∀ j < i, D * 2^j ≤ 2^i → ∀ᶠ N in atTop,
        Screen.Family (in_band β.property).1.le K B δ N l (2^i) (2^j)) :
    ∃ A > (0:ℝ), ∀ β : Band, ∀ i K, K₀ ≤ K → Violation β K C l i →
      Regular (X β) (1+δ) A (2^i) := by
  have h₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨max ((D:ℝ)^(1+δ)) (4 * slidingConstant * (343*C*B)),by positivity,?_⟩
  exact fun β i K hk h =>
    h.regular_of_screen hl hC (hK.trans hk) hδ.le hB hD hs (hp β i K hk h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
