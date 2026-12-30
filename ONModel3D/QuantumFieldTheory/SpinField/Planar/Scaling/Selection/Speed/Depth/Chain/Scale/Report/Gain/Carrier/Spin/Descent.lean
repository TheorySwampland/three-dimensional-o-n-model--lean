module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of the whole state of one input in every moment, first in the
free cubes and then in the law of the spins. The constants do not depend
on the number of levels or on their scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Meet
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {E : Type*} [NormedAddCommGroup E]

theorem state_decay {H : ℝ} (hH : 0 < H) (hp : Pin H) {q : ℕ} (hq : 0 < q) (m p : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {A : Type} [Fintype A]
      {ν : ProbabilityMeasure Ω} {K : Channel (width m) A} {c : Law A} {ℓ t u v s : ℕ → ℕ}
      {U : ℕ → Sensor Ω A} {η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
      {𝒳 : Set (Ω → ℝ)} {𝒱 : ℕ → Set (Ω → A → ℝ)} {n : ℕ} {X : Ω → ℝ} {V : Ω → A → ℝ} {M : ℝ},
      Course ν K c q ℓ t u v s U C η low coef 𝒳 𝒱 n → 2*((width m:ℝ)^3*H*η) ≤ 1 → X ∈ 𝒳 →
      IsBoundedObservable X → DependsOn X (box (u 0) : Set Site) → V ∈ 𝒱 0 → 0 < M →
      (∀ σ, |X σ| ≤ M) → (∀ σ, total V σ ≤ M) → ∀ l ≤ n,
        size (p+1) (u l) (evolve K c ℓ t u U low coef X V l).1 ≤ D*M*ρ^l ∧
        size (p+1) (reach (ℓ l)) (total (evolve K c ℓ t u U low coef X V l).2) ≤ D*M*ρ^l ∧
        (l < n → ‖coef l (evolve K c ℓ t u U low coef X V l).1‖ ≤ C*M*(1/2)^l) := by
  obtain ⟨w,_,ρ₂,hρ₂,hprivate⟩ := private_decay hH hp hq m p
  obtain ⟨D₀,hD₀,ρ₀,hρ₀,hhigh⟩ := hidden_decay (E := E) hH hp hq m w hC
  obtain ⟨D₁,hD₁,ρ₁,hρ₁,hhidden⟩ := hidden_decay (E := E) hH hp hq m p hC
  obtain ⟨C₂,hC₂,hgather⟩ := size_gather hH hp w q hq
  let N : ℝ := (box m).card
  let B := N*H+N*(C*C)+C₂*(N^((w+1:ℕ):ℝ)⁻¹*D₀+N*D₀)+1
  have hB : 0 < B := by positivity
  obtain ⟨D₂,hD₂,hprivate⟩ := hprivate B hB
  let ρ := max ρ₁ ρ₂
  refine ⟨max D₁ D₂,by positivity,ρ,⟨hρ₁.1.trans_le (le_max_left _ _),max_lt hρ₁.2 hρ₂.2⟩,?_⟩
  intro A _ ν K c ℓ t u v s U η low coef 𝒳 𝒱 n X V M h hη hX hb hs hV hM hXM hVM
  let S (l : ℕ) := evolve K c ℓ t u U low coef X V l
  have hmem (l : ℕ) (hl : l ≤ n) := h.member hX hb hs hV l hl
  have hstep (l : ℕ) (_ : l < n) : (S (l+1)).1 =
      descend m (t l) (u (l+1)) (low l) (coef l (S l).1) (S l).1 := rfl
  have h₁ := hhidden (G := fun l => (S l).1) h.steps h.removal hη (fun l hl => (hmem l hl).1) hb hs
    hM hXM hstep
  have h₀ := hhigh (G := fun l => (S l).1) h.steps h.removal hη (fun l hl => (hmem l hl).1) hb hs
    hM hXM hstep
  let Y (l : ℕ) (σ : Ω) : ℝ := if l < n then (S l).1 σ-low l (coef l (S l).1) σ else 0
  have hY (l : ℕ) (hl : l < n) : Y l = fun σ => (S l).1 σ-low l (coef l (S l).1) σ :=
    funext fun σ => ite_eq_left hl
  have hY' (l : ℕ) (hl : ¬l < n) : Y l = fun _ => 0 := funext fun σ => ite_eq_right hl
  have hYb (l : ℕ) : IsBoundedObservable (Y l) := by
    by_cases hl : l < n
    · rw [hY l hl]; exact (hmem l hl.le).2.1.sub ((h.removal l hl).bounded _)
    · rw [hY' l hl]; exact .of_continuous continuous_const
  have hYs (l : ℕ) : DependsOn (Y l) (box (v l) : Set Site) := by
    by_cases hl : l < n
    · rw [hY l hl]
      exact fun σ τ e => congrArg₂ (· - ·) ((hmem l hl.le).2.2.1.mono (Finset.coe_subset.mpr
        (Cut.box_subset (h.steps.larger l))) e) ((h.removal l hl).support _ e)
    · rw [hY' l hl]; exact fun _ _ _ => rfl
  have hu (l : ℕ) : 1 ≤ u l := h.steps.positive l
  have hroom (l : ℕ) : t l*m+4*u l ≤ 4*u (l+1) := by
    have := h.steps.inside l
    have := h.steps.larger l
    omega
  have hsplit (l k : ℕ) (hl : l < n) : size (k+1) (u (l+1)) (gather (t l) m (Y l)) ≤
      size (k+1) (u (l+1)) (gather (t l) m (S l).1)+N*(C*(C*M)) := by
    have hG := (hmem l hl.le).2.1
    have hr := h.removal l hl
    have hl₁ := gather_bounded (t l) m (hr.bounded (coef l (S l).1))
    have hcoef : ‖coef l (S l).1‖ ≤ C*M := ((h₁ l hl.le).2.2.2.1 hl).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have hlow (σ : Ω) : |-gather (t l) m (low l (coef l (S l).1)) σ| ≤ N*(C*(C*M)) := by
      rw [abs_neg]
      refine (gather_abs _ _ _ _).trans ((sum_le_card_nsmul _ _ (C*(C*M)) fun e _ => ?_).trans_eq
        (nsmul_eq_mul _ _))
      exact (hr.size _ _).trans (mul_le_mul_of_nonneg_left hcoef hC.le)
    have he : gather (t l) m (Y l) = fun σ => gather (t l) m (S l).1 σ+
        -gather (t l) m (low l (coef l (S l).1)) σ := by
      rw [hY l hl]
      funext σ
      unfold gather
      rw [sum_sub_distrib,sub_eq_add_neg]
    rw [he]
    refine (size_add (gather_bounded _ m hG) (by omega) _).trans (add_le_add le_rfl ?_)
    exact size_bound hlow hl₁.1.neg _ _
  have h₂ := hprivate (U := U) (c := c) (V := fun l => (S l).2) (Y := Y) (M := M) h.interior h.steps
    h.cells hM hYb hYs (fun l hl => (h.change l hl).bounded _ (hmem l hl).2.2.2)
    (fun l hl => (h.change l hl).support _ (hmem l hl).2.2.2)
    (fun l hl => h.outward l hl _ (hmem l hl.le).2.2.2) (fun l hl => by rw [hY l hl]; rfl)
    (fun l hl => h.shrink l hl _ (hmem l hl.le).2.2.2) (fun l hl => ?_) (fun l hl => ?_) ?_
  · intro l hl
    have hp₁ : ρ₁^l ≤ ρ^l := pow_le_pow_left₀ hρ₁.1.le (le_max_left _ _) l
    have hp₂ : ρ₂^l ≤ ρ^l := pow_le_pow_left₀ hρ₂.1.le (le_max_right _ _) l
    refine ⟨(h₁ l hl).2.2.2.2.trans ?_,(h₂ l hl).trans ?_,(h₁ l hl).2.2.2.1⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le) hp₁
        (pow_nonneg hρ₁.1.le _) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le) hp₂
        (pow_nonneg hρ₂.1.le _) (by positivity)
  · obtain ⟨hG,hGs,hG₁,_,_⟩ := h₁ l hl.le
    have hr := h.removal l hl
    have hcoef := (h₁ l hl.le).2.2.2.1 hl
    have h₃ := mean_gather hH hp (hu l) hG hGs (hroom l) (n := m)
    have hl₁ := gather_bounded (t l) m (hr.bounded (coef l (S l).1))
    have hlow (σ : Ω) : |-gather (t l) m (low l (coef l (S l).1)) σ| ≤ N*(C*(C*M*(1/2)^l)) := by
      rw [abs_neg]
      refine (gather_abs _ _ _ _).trans ((sum_le_card_nsmul _ _ (C*(C*M*(1/2)^l)) fun e _ =>
        ?_).trans_eq (nsmul_eq_mul _ _))
      exact (hr.size _ _).trans (mul_le_mul_of_nonneg_left hcoef hC.le)
    have he : gather (t l) m (Y l) = fun σ => gather (t l) m (S l).1 σ+
        -gather (t l) m (low l (coef l (S l).1)) σ := by
      rw [hY l hl]
      funext σ
      unfold gather
      rw [sum_sub_distrib,sub_eq_add_neg]
    rw [he]
    refine (size_add (gather_bounded _ m hG) le_rfl _).trans ((add_le_add (h₃.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG₁ hH.le) (Nat.cast_nonneg _)))
      (size_bound hlow hl₁.1.neg 0 _)).trans ?_)
    have hx : 0 ≤ C₂*(N^((w+1:ℕ):ℝ)⁻¹*D₀+N*D₀)*(M*(1/2)^l) := by positivity
    have hy : 0 ≤ M*(1/2:ℝ)^l := by positivity
    change N*(H*(M*(1/2)^l))+N*(C*(C*M*(1/2)^l)) ≤ B*M*(1/2)^l
    unfold B
    linarith only [hx,hy]
  · obtain ⟨hG,hGs,_,_,hG₂⟩ := h₀ l hl.le
    have h₃ := hgather (hu l) (h.steps.spaced l) hG hGs (R := u (l+1)) (n := m)
      fun e he => grid_cube he (hroom l)
    have h₄ := hG₂.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ₀.1.le hρ₀.2.le))
    have h₅ := (size_order hG (show 1 ≤ w+1 by omega) (u l)).trans h₄
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have h₆ : 0 ≤ N^((w+1:ℕ):ℝ)⁻¹ := Real.rpow_nonneg hN _
    have h₇ := h₃.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₄ h₆)
      (mul_le_mul_of_nonneg_left h₅ hN)) hC₂.le)
    refine (hsplit l w hl).trans ((add_le_add h₇ le_rfl).trans ?_)
    have hx : 0 ≤ N*H*M := by positivity
    unfold B
    linarith only [hx,hM]
  · refine size_bound (fun σ => ?_) (total_bounded ((h.change 0 (Nat.zero_le _)).bounded _ hV)).1 _ _
    rw [abs_of_nonneg (total_nonneg _ _)]
    exact hVM σ

/-- From a free cube to the law of the spins. -/
theorem law_size {H : ℝ} (hH : 0 < H) (hp : Pin H) {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 1 ≤ r) {X : Ω → ℝ}
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) (w : ℕ) :
    lpNorm X (w+1:ℕ) ν.toMeasure ≤ max H 1*size (w+1) r X := by
  have hY : IsBoundedObservable fun σ => |X σ|^(w+1) := by
    obtain ⟨B,hB⟩ := hX.2
    exact ⟨hX.1.abs.pow_const _,B^(w+1),fun σ => by
      rw [abs_pow,abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) _⟩
  have h := volume_bound hH hp hν hr hY fun σ τ e => congrArg (|·|^(w+1)) (hs e)
  simp only [abs_pow,abs_abs] at h
  have hpow : lpNorm X (w+1:ℕ) ν.toMeasure^(w+1) = ∫ σ, |X σ|^(w+1) ∂ν.toMeasure := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      hX.1.aestronglyMeasurable,ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast,Real.norm_eq_abs]
    exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by omega)
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (mul_nonneg (zero_le_one.trans (le_max_right _ _))
    (size_nonneg _ _ _)) (show w+1 ≠ 0 by omega)).mp ?_
  rw [hpow,mul_pow,size_pow hX]
  refine h.trans (mul_le_mul_of_nonneg_right ((le_max_left H 1).trans
    (le_self_pow₀ (le_max_right H 1) (by omega))) (integral_nonneg fun _ => by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
