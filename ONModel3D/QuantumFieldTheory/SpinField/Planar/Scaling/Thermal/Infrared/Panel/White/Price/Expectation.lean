module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Expectation.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Rate.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expected deletion debit over all active centers in a stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset Filter MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale (State radius leg Q D margin)
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

def debitBudget (K : ℝ) : ℝ :=
  Price.rowConstant 1 (3/2-2*t.α) * t.J * t.debitConstant K

theorem debitBudget_nonneg (K : ℝ) : 0 ≤ t.debitBudget K := by
  have hα := t.resolution.growth.pos
  have hρ : 2*(3/2-2*t.α) < 3 := by linarith only [hα]
  have hsc := Price.shellConstant_one hρ
  unfold debitBudget debitConstant Price.rowConstant
  positivity

private theorem debit_row (K : ℝ) {i : ℕ} (hi : i < t.f)
    (small : 8*Real.exp 1*t.debitBudget K*N^(-(margin t.α/2)) ≤ 1/2) (x : Site) :
    N^3 * (t.cost i * ∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
        ∏ p ∈ S, t.cost p.2 * t.cellFactor K i S p) ≤
      (16*Real.exp 1*t.debitBudget K)*N^(-(margin t.α/2)) := by
  let z := t.height (i+1)
  let e := t.δ - 3 - Q ν t.r N (t.height i) + 4*t.σ
  let v := t.δ - Equator.Window.Ramp.Budget.Plan.Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)
  let ρ := 3/2-2*t.α
  let b := t.debitConstant K
  let X := t.debitPositions U i x
  let J := range i
  let B := fun p : Site × ℕ => t.cost p.2 * b *
    N^(Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ)
  let M := ∑ S ∈ (X ×ˢ J).powerset.erase ∅,
    ∏ p ∈ S, B p * (1 + ∑ q ∈ S.erase p, Price.kernel (N^z) ρ p.1 q.1)
  have hn := t.size.base
  have hb : 0 ≤ b := by unfold b debitConstant; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith only [t.resolution.growth.small]
  have hρ' : 2*ρ < 3 := by dsimp [ρ]; linarith only [t.resolution.growth.pos]
  have hconst : 0 ≤ Price.rowConstant 1 ρ := by
    have hs := Price.shellConstant_one hρ'
    unfold Price.rowConstant
    positivity
  have hj : (J.card : ℝ) ≤ t.J := by
    rw [card_range]
    exact Nat.cast_le.mpr (hi.le.trans t.stop.index)
  have hJ : Price.rowConstant 1 ρ * J.card * b ≤ t.debitBudget K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hconst) hb
  have hB₀ (p : Site × ℕ) : 0 ≤ B p :=
    mul_nonneg (mul_nonneg (t.cost_pos _).le hb) (Real.rpow_nonneg hn.le _)
  have hB (p : Site × ℕ) (hp : p ∈ X ×ˢ J) : B p ≤ b*N^e := by
    let a := Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ
    let w := Q ν t.r N (t.height p.2) -
      Equator.Window.Ramp.Budget.Plan.Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height p.2)
    have hp' : p.2 ≤ t.f := (mem_range.mp (mem_product.mp hp).2).le.trans hi.le
    have hc := t.cost_bound p.2
    have hw := t.stopped_weight hp'
    calc
      _ ≤ N^(t.δ-3-Equator.Window.Ramp.Budget.Plan.Scale.k t.α
          (Q ν t.r N) (D ν t.r N) (t.height p.2))*b*N^a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb) (Real.rpow_nonneg hn.le _)
      _ = b * (N^(t.δ-3-Equator.Window.Ramp.Budget.Plan.Scale.k t.α
          (Q ν t.r N) (D ν t.r N) (t.height p.2)) * N^a) := by ring
      _ = b * N^(e+w) := by
        rw [← Real.rpow_add hn]
        congr 2
        dsimp [e,w,a]
        ring
      _ = b*N^e*N^w := by rw [Real.rpow_add hn e w, mul_assoc]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hw
  have hgaps := t.price_margin hi
  have hsmall : 8*Real.exp 1*(Price.rowConstant 1 ρ * J.card * b * N^(3*z+e)) ≤ 1/2 := by
    apply le_trans _ small
    have hP := Real.rpow_le_rpow_of_exponent_le t.size.one hgaps.1
    have hB := mul_le_mul hJ hP (Real.rpow_nonneg hn.le _) (t.debitBudget_nonneg K)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 8*Real.exp 1)
  have hmain := Price.active_total X J t.resolution.large (t.height_nonneg (i+1))
    (by norm_num : (1:ℝ) ≤ 1) hρ hρ' hb
    (fun p hp q hq => by simpa only [one_mul] using t.debitPositions_dist hp hq)
    B hB₀ hB hsmall hgaps.2
  have hcomp : (∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
        ∏ p ∈ S, t.cost p.2 * t.cellFactor K i S p) = M := by
    unfold debitTable M
    refine sum_congr rfl fun S _ => prod_congr rfl fun p _ => ?_
    unfold cellFactor
    dsimp only [B,b,z,ρ]
    ring
  have hM : 0 ≤ M := sum_nonneg fun S _ => prod_nonneg fun p _ =>
    mul_nonneg (hB₀ p) (add_nonneg zero_le_one
      (sum_nonneg fun q _ => Price.kernel_nonneg (Real.rpow_nonneg hn.le _) _ _ _))
  have hc : N^3 * t.cost i ≤ N^v := by
    refine (mul_le_mul_of_nonneg_left (t.cost_bound i) (by positivity)).trans_eq ?_
    rw [← Real.rpow_ofNat, ← Real.rpow_add hn]
    congr 1
    dsimp [v]
    ring
  rw [hcomp, ← mul_assoc]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 16*Real.exp 1))
    (Real.rpow_nonneg hn.le (-(margin t.α/2)))
  exact ((mul_le_mul_of_nonneg_right hc hM).trans hmain).trans (by
    simpa only [mul_assoc] using hh)

theorem debit_integral (K : ℝ) {i : ℕ} (hi : i < t.f) {c : Site}
    (hU : U ⊆ move c (box (2*R)))
    (small : 8*Real.exp 1*t.debitBudget K*N^(-(margin t.α/2)) ≤ 1/2) :
    (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U ∂(t.law U).toMeasure) ≤
      (9*1728*16*Real.exp 1*t.debitBudget K)*N^(-(margin t.α/2)) := by
  let F (x : Site) := t.cost i * ∑ S ∈ (t.debitTable U i x).powerset.erase ∅,
    ∏ p ∈ S, t.cost p.2 * t.cellFactor K i S p
  let A := (16*Real.exp 1*t.debitBudget K)*N^(-(margin t.α/2))
  have hN : 0 < N^3 := pow_pos t.size.base _
  have hA : 0 ≤ A := by
    have h := t.debitBudget_nonneg K
    have hn := t.size.base.le
    unfold A
    positivity
  refine (t.debit_integral_expand K hi.le).trans ?_
  have hsum : (∑ x ∈ U.image (cell t.r), F x) ≤ 1728*A := by
    calc
      _ ≤ ∑ _x ∈ U.image (cell t.r), A/N^3 := sum_le_sum fun x _ =>
        (le_div_iff₀' hN).mpr (t.debit_row K hi small x)
      _ = ((U.image (cell t.r)).card : ℝ)*(A/N^3) := by simp
      _ ≤ (1728*N^3)*(A/N^3) :=
        mul_le_mul_of_nonneg_right (t.outer_positions hU) (div_nonneg hA hN.le)
      _ = _ := by rw [mul_assoc, mul_div_cancel₀ A hN.ne']
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by unfold A; ring)

/-- Once the row parameters are fixed, a single cutoff works for every
stage and every admissible region in that row. -/
theorem eventual_debit {α : ℝ} (hα : 0 < α) (C : ℝ) (J : ℕ) (K : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ N : ℝ in atTop, ∀ (R : ℕ) (ν : State) (t : Grid ν R N),
        t.α = α → t.C = C → t.J = J →
        ∀ (U : Finset Site) (c : Site) (i : ℕ), i < t.f → U ⊆ move c (box (2*R)) →
          (∫ ω, ∑ a ∈ t.selected ω, ∫ z, t.debit K ω i a z ∂t.exits U ∂(t.law U).toMeasure) ≤
            A*N^(-(margin α/2)) := by
  let ρ := 3/2-2*α
  let B := Price.rowConstant 1 ρ * J * (K^2*C^4*(2:ℝ)^ρ*(32:ℝ)^ρ)
  have hs : 2*ρ < 3 := by dsimp [ρ]; linarith only [hα]
  have hsc := Price.shellConstant_one hs
  have hB : 0 ≤ B := by unfold B Price.rowConstant; positivity
  have hη : 0 < margin α / 2 := by unfold margin; positivity
  refine ⟨9*1728*16*Real.exp 1*B, by positivity, ?_⟩
  filter_upwards [Price.eventual_budget hB hη] with N hN R ν t ha hc hj U c i hi hU
  have he : t.debitBudget K = B := by
    unfold debitBudget debitConstant B ρ
    rw [ha,hc,hj]
  have hsmall := hN.2 (-(margin α/2)) le_rfl
  have h := t.debit_integral K hi hU (by rwa [he,ha])
  rwa [he,ha] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
