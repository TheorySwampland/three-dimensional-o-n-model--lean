module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The approximation of a bounded test may use magnetic observables in a
shell outside its support. The error is read after an update of a larger
cube, where the control at smaller differences of radii applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open Stress.Fixed.Construction.Displacement.Odd
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s K : ℕ} {P : Parity} {A q η : ℝ}
    {F : ProbabilityMeasure (SpinConfiguration 2) → Family}

/-- Approximation of every bounded test on a cube of radius r by an
observable of fixed complexity at radius 4r, after an update of the cube
of radius K r. The correlation length is large at the scale r. -/
def Spread (K : ℕ) (P : Parity)
    (F : ProbabilityMeasure (SpinConfiguration 2) → Family) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    (r:ℝ) * Thermal.m β ≤ θ → ∀ X : Observable, Test r X P → (∀ σ, |X σ| ≤ 1) →
      ∃ Y ∈ F ν n (4*r), Test (3*(4*r)) Y P ∧
        Odd.moment β (K*r) (Report.wall β (K*r) (X - Y)) ≤ δ^6

private theorem bound_scale (hK : 0 < K) (A q : ℝ) (r s : ℕ) (η : ℝ) :
    bound A q (K*r) s (η / (2*(K:ℝ)^q)) = bound A q r s η / 2 := by
  have h₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have h := Real.rpow_pos_of_pos h₀ q
  unfold bound
  rw [Nat.cast_mul,mul_div_assoc,Real.mul_rpow h₀.le (by positivity)]
  field_simp

private theorem compare (hν : Row β ν) (hr : 0 < r) (hK : 12 ≤ K) (hs : K*r ≤ s)
    (hh : Odd.Earlier β ν A q r r s P) (hη : 0 < η) (hX : Test r X P)
    (hY : Test (3*(4*r)) Y P)
    (hM : Odd.moment β (K*r) (Report.wall β (K*r) (X - Y)) ≤ (η / (2*(K:ℝ)^q))^6)
    (hy : mirror ν Y s ≤ bound A q (4*r) s (η / (2*((4:ℕ):ℝ)^q))) :
    mirror ν X s ≤ bound A q r s η := by
  have hKr : 12*r ≤ K*r := Nat.mul_le_mul_right r hK
  have hx : Test (3*(4*r)) X P :=
    ⟨hX.bounded,dependsOn_box_mono (by omega) hX.support,hX.invariant,hX.odd⟩
  have he : Test (3*(4*r)) (X - Y) P := hx.sub hY
  have hw : Test (K*r) (Report.wall β (K*r) (X - Y)) P := wall_test he (by omega) (by omega)
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hh (K*r) s (by omega) (by omega) hs (by omega) _ _ hw (by positivity) hM
  rw [mirror_wall hν he.bounded (dependsOn_box_mono (by omega) he.support) (by omega) hs,
    bound_scale (by omega)] at h
  rw [bound_scale (by decide)] at hy
  have htri := add_le hν ((he.local ν).enlarge (by omega : 3*(4*r) ≤ s))
    ((hY.local ν).enlarge (by omega : 3*(4*r) ≤ s))
  rw [sub_add_cancel] at htri
  linarith only [htri,h,hy]

theorem reduces_of_spread (hK : 12 ≤ K) (ha : Spread K P F) (hm : Detection q P F) :
    Reduces q P := by
  intro η hη
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨n,θ,hθ,hn⟩ := ha (η / (2*(K:ℝ)^q)) (by positivity)
  obtain ⟨k,U,hu⟩ := hm n (η / (2*((4:ℕ):ℝ)^q)) (by positivity)
  refine ⟨max (4*k) K,max U 0,θ,hθ,?_⟩
  have hl : Tendsto (fun r : ℕ => 4*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide : 0 < 4)) tendsto_id
  filter_upwards [hn,hl.eventually hu,eventually_gt_atTop 0]
    with r hra hru hr β ν hν hw s hs A hA hh
  have h₁ := (Nat.mul_le_mul_right r (le_max_left (4*k) K)).trans hs
  have h₂ := (Nat.mul_le_mul_right r (le_max_right (4*k) K)).trans hs
  refine unit_sup ?_
  intro X hX hx
  obtain ⟨Y,hf,hy,he⟩ := hra β ν hν hw X hX hx
  have h₃ : Odd.Earlier β ν A q (4*r) (4*r) s P := fun t l ht ht' htl hl =>
    hh t l (by omega) ht' htl (by omega)
  have hb := hru β ν hν s (by rw [← mul_assoc,mul_comm k 4]; exact h₁) A
    ((le_max_left _ _).trans hA) h₃ Y hf hy
  refine (compare hν hr hK h₂ hh hη hX hy he hb).trans_eq ?_
  unfold bound
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
