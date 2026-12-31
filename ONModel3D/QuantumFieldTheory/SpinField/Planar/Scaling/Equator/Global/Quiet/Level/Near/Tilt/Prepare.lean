module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prepare the normalized vector relative to the angular
background. The polynomial cost involves only the size of the
change measured in the tilted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open scoped Topology
open Critical Filter MeasureTheory Real UniqueCFT.Modular
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info)
open NormedSpace (normalize norm_normalize)
open Fan (height widthCost widthCost_pos capCost capCost_pos)

def sectorPrice : ℝ := 4 * exp ((2 + 5*(1:ℝ)^2/(2*rate))/2)

def allowance : ℝ := (sectorPrice+4) * widthCost 1 + (capCost+2)

theorem allowance_pos : 0 < allowance := by
  have := widthCost_pos (B := 1) zero_lt_one
  have := capCost_pos
  unfold allowance sectorPrice
  positivity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {x y : Lp ℝ 2 Q.toMeasure} {u : Field 2 → ℝ}
    {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}
    {A τ k : ℝ}

private theorem price_width (hA : 1 ≤ A) (hk : 1 ≤ k) :
    (sectorPrice+4) * (A^2*Fan.width A k) + (capCost+2)/k ≤
      allowance * A^4 * (1+log k)/k := by
  have hk₀ := zero_lt_one.trans_le hk
  have hc : 0 < sectorPrice := by unfold sectorPrice; positivity
  have hd := capCost_pos
  have h₁ : 1 ≤ A^4 * (1+log k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (le_add_of_nonneg_right (log_nonneg hk))
  have h₂ := Fan.width_le hA (B := 1) zero_lt_one hk
  rw [mul_one] at h₂
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ sectorPrice+4))
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ capCost+2) h₁)
      hk₀.le)).trans_eq ?_
  unfold allowance
  ring

def Sectors (M : VonNeumannAlgebra H) (J : space Q →ₗᵢ[ℂ] H) (P : FieldLaw 2)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (y u : Field 2 → ℝ) (A : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → 4*(A^2*s) ≤ 1 → ∃ v : Field 2 → ℝ,
    MemLp (fun w => exp (y w)*exp (v w)) 2 Q.toMeasure ∧
    AEStronglyMeasurable[info future] v Q.toMeasure ∧
    Tame P.toMeasure rate A v ∧ Tame P.toMeasure rate (A*s) (u-v) ∧ Grid M J P ht s A v

theorem prepare (hL : Law J P y) (hy : J (expVector he) ≠ 0)
    {b : ℕ → ℝ} {B : ℕ → Field 2 → ℝ}
    (hB : ∀ n, TraceAction M J (b n) (B n))
    (hτ : 0 < τ) (hb : ∀ n, Tame Q.toMeasure rate τ (Dyson.reading (hB n)))
    (hx : Tendsto (fun n => Dyson.reading (hB n)) atTop (𝓝 x)) (hr : Dyson.sweep ht x = y)
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht) (hA : 1 ≤ A)
    (hu : MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hn : 1 ≤ ‖wave J he hu‖) (ht' : Tame P.toMeasure rate A u)
    (hs : Sectors M J P ht y u A) :
    Prepares M (normalize (J (expVector he))) (normalize (wave J he hu)) (allowance*A^4) := by
  intro k hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hA' := zero_lt_one.trans_le hA
  have hk₀ := zero_lt_one.trans_le hk'
  let s := Fan.width A k
  have hs' : 0 < s := Fan.width_pos hA' hk'
  have h₁ : 0 < A^2*s := by positivity
  have h₂ := price_width hA hk'
  by_cases hc : 4*(A^2*s) ≤ 1
  · have hw : s ≤ 1 := by
      have hp : s ≤ A^2*s := le_mul_of_one_le_left hs'.le (one_le_pow₀ hA)
      linarith only [hp,hc]
    obtain ⟨v,hv,hg',htv,hd,g⟩ := hs s hs' hw hc
    obtain ⟨Z,hZ,hb',hZ'⟩ := g.prepare hL hy hB hτ hb hx hr hΩ hg hs' hw hA' hk' hv hg' htv
    have hi : ‖wave J he hu - wave J he hv‖ ≤ sectorPrice * (A^2*s) * ‖wave J he hu‖ :=
      sector hL hy hu hv hf hg' hA zero_lt_one hs' hc hn (by rw [mul_one]; exact ht')
        (by rw [mul_one]; exact hd)
    obtain ⟨Y,hY,hb'',hY'⟩ := Fan.normalize hn hi hZ hZ'
    refine ⟨Y,hY,hb''.trans (hb'.trans (Fan.budget_le hA' hk' hw)),?_⟩
    rw [Complex.coe_smul] at hY'
    exact hY'.trans ((add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)) h₁.le) le_rfl).trans h₂)
  · refine ⟨0,zero_mem _,by rw [norm_zero]; exact (exp_pos _).le,?_⟩
    rw [zero_apply,sub_zero,norm_normalize (norm_ne_zero_iff.mp (zero_lt_one.trans_le hn).ne')]
    have h₃ : 0 < sectorPrice := by unfold sectorPrice; positivity
    have h₄ := div_pos (add_pos capCost_pos two_pos) hk₀
    apply le_trans _ h₂
    linarith only [mul_pos h₃ h₁,h₄,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
