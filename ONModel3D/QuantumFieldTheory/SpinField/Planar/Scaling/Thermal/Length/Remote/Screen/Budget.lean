module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Average
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! An averaged bound over waves pays for one simultaneous
choice of the wave table on all crossing paths. The spatial
width used to count distinct levels appears only once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open MeasureTheory NonGaussian
open Budget (Segment)
open NonGaussian.Height.Wave (Space)
open Critical
open Weak (erase ghost)
open scoped ENNReal Classical

variable {I Ω E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s t L n k : ℕ} {U V D h a K A : ℝ} {hh : 0 ≤ h}

theorem count_le (ht : 1 ≤ t) (hV : 0 < V) (hs : (s:ℝ) ≤ V*n*t) :
    ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / V) ≤ (n:ℝ≥0∞) * (box t).card := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hc : (t:ℝ)^3 ≤ (box t).card := by exact_mod_cast cube_le_card_box t
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ V * n * (t:ℝ)^3 / V := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ ht').mpr hs) (by positivity)) hV.le
    _ = (n:ℝ)*(t:ℝ)^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

variable {G : Bridge.Graph I E} {S : Finset I} {P : Site → I}
    {Q : Option I → ℝ} {x : I} {p : I → Site} {loc : Option I → Site}
    {Z : Set Site} {J : List Segment} {F R : Segment → Ω → Space → ℝ}

theorem payment (φ : Ω → Site → ℝ)
    (ht : 1 ≤ t) (hl : 1 ≤ L) (hs : 6*t ≤ s)
    (hV : 0 < V) (hn : (s:ℝ) ≤ V*n*t)
    (hK : 2 ≤ K) (hL : (L+3)*t ≤ 2^k)
    (ho : ∀ e ∈ J, k ≤ e.u ∧ e.u ≤ e.v)
    (hp : ∀ i, loc (some i) = p i) (hy : ∀ i ∈ box (3*s), p (P i) = i)
    (hx : p x ∉ box (2*s))
    (hj : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i-p j‖ = 1)
    (hF : ∀ e ∈ J, ∀ y, Measurable fun ω => F e ω y)
    (hR : ∀ e ∈ J, ∀ y, Measurable fun ω => R e ω y)
    (hsf : ∀ ω, Surface (φ ω) U s t n)
    (ha : ∀ ω, Accurate (φ ω) Z A J (fun e => F e ω) (fun e => R e ω) t)
    (hZ : ∀ ω y, 0 ≤ φ ω y → φ ω y < 4*(n:ℝ)*t*U+U →
      ∀ i, y-i ∈ box (4*t) → i ∈ Z)
    (hD : 0 < D)
    (hc : NonGaussian.Height.total μ (ends P s Z)
      (Bridge.ordinary (ghost G S hh) (erase*Q) (some x))
      (NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F R)) ≤
      ENNReal.ofReal (D/2)) :
    ∃ u : Plan p s t L,
      u.Supply (ghost G S hh) Q x (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / V)) ∧
      u.expense (ghost G S hh) Q x P ≤ ENNReal.ofReal D := by
  obtain ⟨ω,hω⟩ := some_table (ghost G S hh) Q x P (half_pos hD)
    (fun i hi => (hp _).trans (hy i hi)) hF hR hc
  rw [show 2 * (D/2) = D by ring] at hω
  have h₀ := stable (Z := Z) (a := a) (A := A) (F := F) (G := R)
    (ω := ω) hL hs hK ho hp hy
  have h₁ : 4*t ≤ 2^k := by
    exact (Nat.mul_le_mul_right t (by omega : 4 ≤ L+3)).trans hL
  have h₃ := h₀.records hl (hsf ω) (preserves h₁ hs hK ho hp hy (ha ω) (hZ ω))
  refine ⟨h₀.plan,?_,hω⟩
  intro w hw hit
  exact (count_le ht hV hn).trans (h₀.plan.supply_records h₃ (hsf ω) ht hx hj w hw hit)

omit [IsProbabilityMeasure μ] in
theorem cost {T : Type} [Fintype T] {Y B d : ℝ}
    (hV : 0 < V) (hd : 0 ≤ d) (hY : 0 ≤ Y)
    (hb : 2 * (Fintype.card T : ℝ) * V * d^J.length ≤ B)
    (parts : T → Set Site)
    (W : T → Option I → List (Option I) → Ω → ℝ≥0∞)
    (hc : ∀ i ∈ box (3*s), i ∈ Z → ∃ r, i ∈ parts r ∧
      ∀ w ω, NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F R)
        (some (P i)) w ω = W r (some (P i)) w ω)
    (hu : ∀ r, NonGaussian.Height.total μ (ends P s (parts r))
      (Bridge.ordinary (ghost G S hh) (erase*Q) (some x)) (W r) ≤
      ENNReal.ofReal (d^J.length) * ENNReal.ofReal Y) :
    NonGaussian.Height.total μ (ends P s Z)
      (Bridge.ordinary (ghost G S hh) (erase*Q) (some x))
      (NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F R)) ≤
      ENNReal.ofReal (B / V * Y / 2) := by
  refine (charts (ghost G S hh) Q x P parts W hc hu).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 * (Fintype.card T : ℝ) * V * d^J.length) / V * Y / 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hV.le) hY) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
