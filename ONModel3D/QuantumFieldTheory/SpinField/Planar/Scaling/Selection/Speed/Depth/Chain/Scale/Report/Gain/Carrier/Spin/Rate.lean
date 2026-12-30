module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Decay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every fixed moment along a ladder decays geometrically as soon as the
mean does. The auxiliary high order and the number of levels read at
once are chosen from the rate of the mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

private theorem slow {a : ℕ → ℝ} {C B L M ζ : ℝ} {J : ℕ} (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hζ : 1 ≤ ζ) (hJ : 0 < J) (h₀ : a 0 ≤ M) (ha : ∀ l, 0 ≤ a l)
    (hone : ∀ l, a (l+1) ≤ B*(a l+M)) (hC : 2*C ≤ ζ^J)
    (hmany : ∀ l, a (l+J) ≤ C*ζ^J*a l+L*M) :
    ∀ l, a l ≤ ((2*B)^J+2*L)*M*(ζ^2)^l := by
  have hfirst (l : ℕ) : a l ≤ (2*B)^l*M := by
    induction l with
    | zero => simpa only [pow_zero,one_mul] using h₀
    | succ l ih =>
      have h₁ : 1 ≤ (2*B)^l := one_le_pow₀ (by linarith only [hB])
      calc
        _ ≤ B*(a l+M) := hone l
        _ ≤ B*((2*B)^l*M+(2*B)^l*M) := mul_le_mul_of_nonneg_left
          (add_le_add ih (le_mul_of_one_le_left hM h₁)) (zero_le_one.trans hB)
        _ = _ := by rw [pow_succ]; ring
  let A := (2*B)^J+2*L
  have hA : 0 ≤ A := by have := zero_le_one.trans hB; positivity
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have hκ : 1 ≤ (ζ^2)^l := one_le_pow₀ (one_le_pow₀ hζ)
    rcases lt_or_ge l J with h | h
    · refine (hfirst l).trans ?_
      have h₁ : (2*B)^l ≤ A := (pow_le_pow_right₀ (by linarith only [hB]) h.le).trans
        (le_add_of_nonneg_right (by positivity))
      exact (mul_le_mul_of_nonneg_right h₁ hM).trans (le_mul_of_one_le_right (by positivity) hκ)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
      have h₁ := ih i (by omega)
      have h₂ : C*ζ^J ≤ (ζ^2)^J/2 := by
        have := mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hζ) J)
        rw [← pow_mul,Nat.mul_comm,pow_mul,sq]
        linarith only [this]
      have h₃ : L*M ≤ A*M*(ζ^2)^(i+J)/2 := by
        have h₄ : 2*L ≤ A := le_add_of_nonneg_left (by have := zero_le_one.trans hB; positivity)
        have h₅ := mul_le_mul_of_nonneg_right h₄ hM
        have h₆ := le_mul_of_one_le_right (mul_nonneg hA hM) hκ
        linarith only [h₅,h₆]
      have h₄ : C*ζ^J*a i ≤ A*M*(ζ^2)^(i+J)/2 := by
        refine (mul_le_mul h₂ h₁ (ha i) (by positivity)).trans_eq ?_
        rw [pow_add]
        ring
      exact (hmany i).trans ((add_le_add h₄ h₃).trans_eq (add_halves _))

private theorem mean_term (M ζ μ : ℝ) (l p : ℕ) :
    (M*(ζ^4)^l)^p*(M*(μ^(8*(p+1)))^l) =
      M^(p+1)*((ζ*μ)^(4*p))^l*(μ^(3*p+7))^l*(μ^l)^(p+1) := by
  simp only [mul_pow,← pow_mul]
  rw [show 8*(p+1)*l = 4*p*l+(3*p+7)*l+l*(p+1) by ring,pow_add,pow_add,pow_succ M,
    show 4*l*p = 4*p*l by ring]
  ring

private theorem high_term (M ζ μ A : ℝ) (l P s : ℕ) :
    (M*(ζ^4)^l)^P*(A*(μ^2)^l)^(3*P+s+1) =
      A^(3*P+s+1)*(M^P*((ζ*μ)^(4*P))^l*(μ^(P+2*s+2))^l*(μ^l)^P) := by
  simp only [mul_pow,← pow_mul]
  rw [show 2*l*(3*P+s+1) = 4*P*l+(P+2*s+2)*l+l*P by ring,pow_add,pow_add,
    show 4*l*P = 4*P*l by ring]
  ring

/-- The order `w+1` of the auxiliary moment depends only on the rate of
the mean, on the wanted order and on the channel. -/
theorem Ladder.decay {H : ℝ} (hH : 0 < H) (hp : Pin H) {q : ℕ} (hq : 0 < q) (m p : ℕ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑ' : ϑ < 1) : ∃ w ≥ p, ∃ C > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
    ∀ {t r β : ℕ → ℕ} {g e : ℕ → Ω → ℝ}, Ladder m q t r β g e → ∀ M > (0:ℝ),
      (∀ l, size 1 (r l) (g l) ≤ M*ϑ^l) → size (w+1) (r 0) (g 0) ≤ M →
      (∀ l, size (w+1) (r (l+1)) (e (l+1)) ≤ M) →
      ∀ l, size (p+1) (r l) (g l) ≤ C*M*ρ^l := by
  let P := p+1
  let μ := ϑ^((8*P:ℕ):ℝ)⁻¹
  have hμ : 0 < μ := Real.rpow_pos_of_pos hϑ _
  have hμ₁ : μ < 1 := Real.rpow_lt_one hϑ.le hϑ' (by positivity)
  have hμϑ : μ^(8*P) = ϑ := Real.rpow_inv_natCast_pow hϑ.le (by unfold P; omega)
  let ζ := μ⁻¹
  have hζ : 1 < ζ := (one_lt_inv₀ hμ).mpr hμ₁
  have hζμ : ζ*μ = 1 := inv_mul_cancel₀ hμ.ne'
  have ht := tendsto_pow_atTop_atTop_of_one_lt hζ
  obtain ⟨w,hw,hw'⟩ := ((eventually_ge_atTop (3*P)).and
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop ((width m:ℝ)^3))).exists
  obtain ⟨C₁,hC₁,hgrowth⟩ := Ladder.growth hH hp w hq
  obtain ⟨j,hj⟩ := ((ht.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (2*C₁)).exists
  obtain ⟨D,hD,hmany⟩ := hgrowth m j
  obtain ⟨D₀,hD₀,hone⟩ := hgrowth m 0
  let N : ℝ := (width m:ℝ)^(3*(j+1))
  let N₀ : ℝ := (width m:ℝ)^(3*(0+1))
  let B := C₁*(N₀^((w+1:ℕ):ℝ)⁻¹+N₀)+D₀+1
  let L := C₁*N+D*(j+1)
  have hN : 0 ≤ N := by positivity
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hL : 0 ≤ L := by positivity
  let A := (2*B)^(j+1)+2*L
  have hA : 0 ≤ A := by have := zero_le_one.trans hB; positivity
  refine ⟨w,by unfold P at hw; omega,1+A^(w+1),by positivity,μ,⟨hμ,hμ₁⟩,?_⟩
  intro t r β g e h M hM hmean hfirst hnew l
  have hroot : N^((w+1:ℕ):ℝ)⁻¹ ≤ ζ^(j+1) := by
    have h₁ : N ≤ (ζ^(j+1))^(w+1) := by
      unfold N
      rw [pow_mul,← pow_mul ζ,Nat.mul_comm (j+1),pow_mul ζ]
      exact pow_le_pow_left₀ (by positivity) hw' _
    refine (Real.rpow_le_rpow hN h₁ (by positivity)).trans_eq ?_
    exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
  have hmean' (l : ℕ) : size 1 (r l) (g l) ≤ M := (hmean l).trans
    (mul_le_of_le_one_right hM.le (pow_le_one₀ hϑ.le hϑ'.le))
  have ha := slow (a := fun l => size (w+1) (r l) (g l)) (C := C₁) (B := B) (L := L) (ζ := ζ)
    (J := j+1) hB hL hM.le hζ.le (by omega) hfirst (fun _ => size_nonneg _ _ _) (fun l => ?_)
    hj (fun l => ?_) l
  · have hsplit := size_split (h.bounded l) (show p ≤ w by unfold P at hw; omega) (r l)
      (τ := M*(ζ^4)^l) (by positivity)
    refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) (by positivity)
      (show p+1 ≠ 0 by omega)).mp (hsplit.trans ?_)
    have h₁ : (M*(ζ^4)^l)^p*size 1 (r l) (g l) ≤ M^P*(μ^l)^P := by
      calc
        _ ≤ (M*(ζ^4)^l)^p*(M*ϑ^l) := mul_le_mul_of_nonneg_left (hmean l) (by positivity)
        _ = M^P*((ζ*μ)^(4*p))^l*(μ^(3*p+7))^l*(μ^l)^P := by
          rw [← hμϑ]
          exact mean_term M ζ μ l p
        _ ≤ _ := by
          rw [hζμ,one_pow,one_pow,mul_one]
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_)
            (by positivity)
          exact pow_le_one₀ (by positivity) (pow_le_one₀ hμ.le hμ₁.le)
    have h₂ : (M*(ζ^4)^l)^(p+1)*(size (w+1) (r l) (g l)/(M*(ζ^4)^l))^(w+1) ≤
        A^(w+1)*(M^P*(μ^l)^P) := by
      have h₃ : size (w+1) (r l) (g l)/(M*(ζ^4)^l) ≤ A*(μ^2)^l := by
        rw [div_le_iff₀ (by positivity)]
        refine ha.trans_eq ?_
        calc
          _ = A*M*(ζ^2)^l*((ζ*μ)^2)^l := by rw [hζμ,one_pow,one_pow,mul_one]
          _ = _ := by ring
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hw
      calc
        _ ≤ (M*(ζ^4)^l)^(p+1)*(A*(μ^2)^l)^(w+1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (size_nonneg _ _ _) (by positivity)) h₃ _) (by positivity)
        _ = A^(w+1)*(M^P*((ζ*μ)^(4*P))^l*(μ^(P+2*s+2))^l*(μ^l)^P) := by
          rw [hs]
          exact high_term M ζ μ A l P s
        _ ≤ _ := by
          rw [hζμ,one_pow,one_pow,mul_one]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) ?_) (by positivity)) (by positivity)
          exact pow_le_one₀ (by positivity) (pow_le_one₀ hμ.le hμ₁.le)
    refine (add_le_add h₁ h₂).trans ?_
    have h₄ : 1+A^(w+1) ≤ (1+A^(w+1))^P :=
      le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by unfold P; omega)
    calc
      _ = (1+A^(w+1))*(M^P*(μ^l)^P) := by ring
      _ ≤ (1+A^(w+1))^P*(M^P*(μ^l)^P) := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = _ := by rw [← mul_pow,← mul_pow,mul_assoc]
  · have h₁ := hone h l
    rw [zero_add,sum_range_one] at h₁
    have h₂ := size_nonneg (w+1) (r l) (g l)
    refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hmean' l) (by positivity))) hC₁.le)
      (mul_le_mul_of_nonneg_left (hnew l) hD₀.le)).trans ?_)
    have h₃ : 0 ≤ C₁*N₀*size (w+1) (r l) (g l) := by positivity
    have h₄ : 0 ≤ D₀*size (w+1) (r l) (g l) := by positivity
    have h₅ : 0 ≤ C₁*N₀^((w+1:ℕ):ℝ)⁻¹*M := by positivity
    change C₁*(N₀^((w+1:ℕ):ℝ)⁻¹*size (w+1) (r l) (g l)+N₀*M)+D₀*M ≤ _
    unfold B
    linarith only [h₂,h₃,h₄,h₅,hM]
  · have h₁ := hmany h l
    refine h₁.trans ?_
    have h₂ : ∑ i ∈ range (j+1), size (w+1) (r (l+i+1)) (e (l+i+1)) ≤ (j+1)*M := by
      refine (sum_le_card_nsmul _ _ M fun i _ => hnew (l+i)).trans_eq ?_
      rw [card_range,nsmul_eq_mul]
      push_cast
      rfl
    have h₃ := mul_le_mul_of_nonneg_right hroot (size_nonneg (w+1) (r l) (g l))
    have h₄ := mul_le_mul_of_nonneg_left (hmean' l) hN
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hC₁.le)
      (mul_le_mul_of_nonneg_left h₂ hD.le)).trans_eq ?_
    unfold L
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
