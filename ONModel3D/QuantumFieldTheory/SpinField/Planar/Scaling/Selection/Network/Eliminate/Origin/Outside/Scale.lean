module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After removing one physical heat interval, the remaining lattice height has both required bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter
open scoped Topology
open Equator.Loop.Time.Light

theorem scale {t : ℕ → ℝ} {r h : ℕ → ℕ} {R u : ℝ}
    (hR : 0 < R)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) atTop (𝓝 R))
    (hu₀ : 4096 < u)
    (hhr : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) atTop (𝓝 u))
    (hr : Tendsto r atTop atTop) :
    let p := fun i => h i - 2*Plane.count t R i
    Tendsto p atTop atTop ∧
      (∀ᶠ i in atTop, 16*(128*r i+1) ≤ p i ∧ h i = p i + 2*Plane.count t R i) ∧
      ∀ K L : ℕ, ∃ D : ℝ, 0 < D ∧
        ∀ᶠ i in atTop, ((L*(K*p i) : ℕ) : ℝ) ≤ D*Real.exp (t i) := by
  intro p
  have hr₁ := hr.eventually_ge_atTop 1
  have hwidth : ∀ᶠ i in atTop, 16*(128*r i+1) ≤ p i ∧ h i = p i + 2*Plane.count t R i := by
    filter_upwards [har.eventually (eventually_ge_nhds (half_lt_self hR)),
      hhr.eventually (eventually_ge_nhds hu₀),hr₁] with i hlow hratio hri
    have hrpos : 0 < (r i : ℝ) := Nat.cast_pos.mpr hri
    rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)] at hlow
    rw [le_div_iff₀ hrpos] at hratio
    have hlarge : 4096 * r i ≤ h i := by exact_mod_cast hratio
    have hcount : (Plane.count t R i : ℝ) ≤ Real.exp (t i) / 2 * R :=
      Nat.floor_le (by positivity)
    have hcount' : (Plane.count t R i : ℝ) ≤ r i := by
      calc
        _ ≤ Real.exp (t i) / 2 * R := hcount
        _ = (R/2) * Real.exp (t i) := by ring
        _ ≤ _ := hlow
    have hc : Plane.count t R i ≤ r i := by exact_mod_cast hcount'
    dsimp [p]
    omega
  refine ⟨tendsto_atTop_mono' _ (hwidth.mono fun i hi => le_trans (by omega) hi.1) hr,
    hwidth,?_⟩
  intro K L
  let D := ((L:ℝ)*K+1) * (u+1) * (2*R)
  have hu : 0 < u+1 := by linarith
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [har.eventually_le_const (show R < 2*R by linarith),
    hhr.eventually_le_const (show u < u+1 by linarith),hr₁] with i hspacing hratio hri
  have hrpos : 0 < (r i : ℝ) := Nat.cast_pos.mpr hri
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at hspacing
  rw [div_le_iff₀ hrpos] at hratio
  have hp : (p i : ℝ) ≤ (h i : ℝ) := Nat.cast_le.mpr (Nat.sub_le ..)
  have hbound : (p i : ℝ) ≤ (u+1)*((2*R)*Real.exp (t i)) :=
    hp.trans (hratio.trans (mul_le_mul_of_nonneg_left hspacing hu.le))
  push_cast
  calc
    (L:ℝ) * (K * (p i : ℝ)) = ((L:ℝ)*K) * (p i : ℝ) := by ring
    _ ≤ ((L:ℝ)*K+1) * (p i : ℝ) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
    _ ≤ ((L:ℝ)*K+1)*((u+1)*((2*R)*Real.exp (t i))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = D*Real.exp (t i) := by unfold D; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
