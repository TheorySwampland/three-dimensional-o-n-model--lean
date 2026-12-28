module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the mirror estimate to a complete exterior in a free
cube. The starting radius is a fixed multiple of the support of
the whole long difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Filter Finset
open Stress.Fixed.Construction.Displacement (InBox)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

def predictionSum (X : ι → Observable) (u : Site) (b n : ℕ) :=
  ∑ i, prediction (jump u b (X i)) n

def Transfer (ν : State) (b K : ℕ) (D A : ℝ) : Prop :=
  ∀ {r n s : ℕ} {u : Site} {ι : Type} [Fintype ι] {X : ι → Observable},
    let R := r+b*s
    let m := 8 * (K*R)
    1 ≤ r → 2*m ≤ n → u ∈ box s → Family ν r X →
      (n:ℝ)^(b+3) * predictionSum X u b n ≤
        D * ((m:ℝ)^(b+3) * predictionSum X u b m +
          A * (R:ℝ)^b * (n:ℝ)^3 * (amplitude ν n / amplitude ν r))

theorem transfer (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hm : Mirrors ν k B) (hk : 1 ≤ k) (hb : 1 ≤ B) (b : ℕ) :
    ∃ (K : ℕ) (D A : ℝ), 2 ≤ K ∧ 0 < D ∧ 0 < A ∧ Transfer ν b K D A := by
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Shell.transfers a.free ht
    (Nat.cast_nonneg (α := ℝ) (b+3))
  obtain ⟨n₀,hh⟩ := eventually_atTop.mp hd
  obtain ⟨K,hK,hK',hK''⟩ := ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop ((8+k)*2^b)).and (eventually_ge_atTop n₀))).exists
  have hc := a.constant_pos
  have hp := taper_pos b
  refine ⟨K,D,taper b * B*C,hK,hD,by positivity,?_⟩
  intro r n s u ι _ X R m hr hn hu hx
  have hR : r ≤ R := Nat.le_add_right ..
  have hl : K*R ≤ m := Nat.le_mul_of_pos_left _ (by decide)
  have h₁ : R ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans hl
  have h₂ : K ≤ m := (Nat.le_mul_of_pos_right _ (hr.trans hR)).trans hl
  have h₃ : 8*R + k*R ≤ m/2^b := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^b),← Nat.add_mul,mul_right_comm]
    exact (Nat.mul_le_mul_right R hK').trans hl
  have h₄ : k*r ≤ m/2^b := (Nat.mul_le_mul_left k hR).trans (by omega)
  have h₅ : k*r ≤ n := h₄.trans ((Nat.div_le_self ..).trans (by omega))
  let E (j : ι) := taper b * (R:ℝ)^b * moment ν r k n (X j)
  have he (j : ι) : (n:ℝ)^(b+3) * prediction (jump u b (X j)) n ≤
      D * ((m:ℝ)^(b+3) * prediction (jump u b (X j)) m + E j) := by
    have hs : InBox ν R (jump u b (X j)) :=
      jump_support (hx.inBox j) a.free hu b
    have hm' : 0 ≤ E j :=
      mul_nonneg (by positivity) (moment_nonneg ..)
    simp only [Real.rpow_natCast] at hh
    refine hh m (hK''.trans h₂) n hn _ (.of_continuous
      (continuous_jump (hx.continuous j) b u)) (hs.enlarge h₁).dependsOn _ hm' ?_
    intro h hlo hhi
    have hg : m/2^b ≤ h/2^b := Nat.div_le_div_right (by omega)
    exact charge a.free (hx.inBox j) hu hr hk le_rfl
      (by omega : 8*R ≤ h/2^b) (h₄.trans hg) hhi
  have hz := sum_le_sum (s := univ) fun j _ => he j
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at hz
  refine hz.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hD.le)
  unfold E
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hm.total a hr (zero_le_one.trans hb) h₅ hx)
    (by positivity : 0 ≤ taper b * (R:ℝ)^b)).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
