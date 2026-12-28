module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Drop.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Drop.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-background determinant bound on the whole temperature
band. The outer site lies in a fixed narrow cone. Any nonnegative
inner site between the selected axial step and that outer site is
admissible, including all bounded inner scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Threshold.Region (InOuter)
open Return (Active)

variable {ν : State} {R r : ℕ} {v : Site} {α B a : ℝ}

private theorem short_upper (hν : Active ν) (hR : 32 ≤ R) :
    Critical.Drop.axial ν (R/32) ≤ pointDecayConstant * 64^3 * A ν R := by
  have h : 1 ≤ R/32 := by omega
  have h₀ : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : (R : ℝ) ≤ 64 * (↑(R/32 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 64*(R/32) by omega)
  have hm : boxSum ν (R/32) ≤ boxSum ν R :=
    Critical.susceptibility_mono hν.regular.nonneg (Nat.div_le_self _ _)
  refine (Record.Axis.regular_upper hν.regular h).trans ?_
  rw [Threshold.boxDensity, A]
  calc
    _ ≤ pointDecayConstant * (boxSum ν R / ((R : ℝ)/64)^3) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (hν.boxSum_pos R).le hm
        (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith only [hu]) _))
        pointDecayConstant_pos.le
    _ = _ := by ring

private theorem plane_read (ν : State) (hr : (r : ℤ) ≤ v 0) :
    Critical.Drop.planeDiff ν ((v 0).toNat-r) r (v - Pi.single 0 (v 0)) =
      twoPoint ν (v - Pi.single 0 (r : ℤ)) - twoPoint ν v := by
  have he : (↑((v 0).toNat-r : ℕ) : ℤ) = v 0 - r := by omega
  rw [Critical.Drop.planeDiff, Critical.Drop.planeValue, Critical.Drop.planeValue,
    Nat.sub_add_cancel (show r ≤ (v 0).toNat by omega), he,
    Int.toNat_of_nonneg (by omega : 0 ≤ v 0), sub_add_cancel,
    show v - Pi.single 0 (v 0) + Pi.single 0 (v 0 - r) =
      v - Pi.single 0 (r : ℤ) by rw [Pi.single_sub]; abel]
  rfl

/-- Only a lower comparison at twice the outer radius is used. -/
theorem at_radius (ha : 0 < a) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ β : Band, ∀ R : ℕ, 32 ≤ R →
      a * A (XY.freeState β) R ≤ Critical.Drop.axial (XY.freeState β) (2*R) →
      ∀ r : ℕ, 2*r ≤ R → ∀ w v x : Site, x ≤ 0 → 0 ≤ w → w ≤ v → (r : ℤ) ≤ w 0 →
        InOuter δ R v →
        b * ((r : ℝ) / R) * A (XY.freeState β) R ≤
          Bridge.background (XY.freeState β) x w v := by
  obtain ⟨δ, b, hδ, hb, h⟩ :=
    narrow ha (mul_pos pointDecayConstant_pos (by norm_num : (0 : ℝ) < 64^3))
  refine ⟨δ, b, hδ, hb, ?_⟩
  intro β R hR hl r hr w v x hx hw hwv hrw hv
  have hv₀ : (R : ℤ) ≤ v 0 := by exact_mod_cast hv.1
  have hv₁ : (v 0).toNat ≤ 2*R := by
    apply Int.toNat_le.mpr
    exact_mod_cast (show (v 0 : ℝ) ≤ 2 * (R : ℝ) by
      linarith only [hv.2.1, Nat.cast_nonneg (α := ℝ) R])
  have hν := Active.band β
  refine le_trans ?_ (background β hx hw hwv hrw)
  rw [← plane_read _ (show (r : ℤ) ≤ v 0 by omega)]
  exact h hν.regular (by omega) (by omega) (by omega) (by simp) hv.2.2
    (hν.A_pos (by omega)).le hl (short_upper hν hR)

/-- For ordinary superlinear marks the cone and its gain are chosen
before the row, the radii, the background and both insertion sites. -/
theorem determinant (hα : 0 < α) (hB : 0 < B) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → ∀ r : ℕ, 2*r ≤ 2^j →
        ∀ w v x : Site, x ≤ 0 → 0 ≤ w → w ≤ v → (r : ℤ) ≤ w 0 →
          InOuter δ (2^j) v →
          b * ((r : ℝ) / (2^j : ℕ)) * A (XY.freeState β) (2^j) ≤
            Bridge.background (XY.freeState β) x w v := by
  obtain ⟨a, ha, hl⟩ := multiple 2 hα hB
  obtain ⟨δ, b, hδ, hb, h⟩ := at_radius ha
  refine ⟨δ, b, hδ, hb, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  filter_upwards [hl, ht.eventually_ge_atTop 32] with j hj hR β hreg
  refine h β _ hR (hj β hreg (Pi.single 0 (↑(2*2^j : ℕ) : ℤ)) ?_)
  rw [Critical.mem_box_norm, Pi.norm_single, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop
