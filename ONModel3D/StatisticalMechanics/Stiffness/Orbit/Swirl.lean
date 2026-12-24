module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit

/-! The rotations in the plane of two axes, written with the two coordinates, are the
one-parameter group of the generator of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Color (swirl)
open Cut (natScale)
open Joint (angle)
open Mark (Axes)
open Pair (IsFrame wave)
open PhaseDiagram.Infrared (Generator flow flow_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {E : Axes N} {X Y : Spin N}

/-- The generator of the plane in the axes at 45 degrees. -/
theorem planeRotation_frame (h : IsFrame E X Y) (v : SpinSpace N) :
    planeRotation X Y v = ⟪E.p, v⟫_ℝ • E.q - ⟪E.q, v⟫_ℝ • E.p := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h1 : planeRotation X Y v = ⟪X.val, v⟫_ℝ • Y.val - ⟪Y.val, v⟫_ℝ • X.val := rfl
  rw [h1, h.first, h.second]
  simp only [real_inner_smul_left, inner_sub_left, inner_add_left]
  generalize (Real.sqrt 2)⁻¹ = k at h2 ⊢
  have h3 (s t : ℝ) (x y : SpinSpace N) : (k * (s - t)) • k • (x + y) - (k * (s + t)) • k • (x - y) =
      (2 * (k * k)) • (s • y - t • x) := by module
  rw [h3, h2, mul_one_div_cancel two_ne_zero, one_smul]

/-- A turn by coordinates is the exponential of the generator. -/
theorem rotation_eq_swirl (h : IsFrame E X Y) (θ : ℝ) (v : Spin N) :
    (Ward.generator (planeRotation X Y) (planeRotation_skew X Y)).rotation θ v.val =
      (swirl E θ v).val := by
  let B := Ward.generator (planeRotation X Y) (planeRotation_skew X Y)
  let p := ⟪E.p, v.val⟫_ℝ
  let q := ⟪E.q, v.val⟫_ℝ
  let s (θ : ℝ) : SpinSpace N := E.join v.val (p * Real.cos θ - q * Real.sin θ)
    (p * Real.sin θ + q * Real.cos θ)
  have hs (θ : ℝ) : HasDerivAt s (B.op (s θ)) θ := by
    have h1 : HasDerivAt (fun θ => p * Real.cos θ - q * Real.sin θ)
        (p * -Real.sin θ - q * Real.cos θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul p).sub ((Real.hasDerivAt_sin θ).const_mul q)
    have h2 : HasDerivAt (fun θ => p * Real.sin θ + q * Real.cos θ)
        (p * Real.cos θ + q * -Real.sin θ) θ :=
      ((Real.hasDerivAt_sin θ).const_mul p).add ((Real.hasDerivAt_cos θ).const_mul q)
    refine (((h1.smul_const E.p).const_add (E.base v.val)).add (h2.smul_const E.q)).congr_deriv ?_
    change _ = planeRotation X Y (s θ)
    rw [planeRotation_frame h, E.p_join, E.q_join]
    module
  let w (θ : ℝ) := B.rotation θ v.val - s θ
  have hw (θ : ℝ) : HasDerivAt w (B.op (w θ)) θ :=
    ((B.hasDerivAt_rotation θ v.val).sub (hs θ)).congr_deriv (map_sub B.op _ _).symm
  have hn (θ : ℝ) : HasDerivAt (fun θ => ⟪w θ, w θ⟫_ℝ) 0 θ := by
    refine ((hw θ).inner ℝ (hw θ)).congr_deriv ?_
    rw [B.skew]
    ring
  have h0 : w 0 = 0 := by
    have h1 : s 0 = v.val := by
      simp only [s, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add]
      exact E.join_self v.val
    simp only [w, B.rotation_zero_apply, h1, sub_self]
  have h1 := is_const_of_deriv_eq_zero (fun θ => (hn θ).differentiableAt) (fun θ => (hn θ).deriv) θ 0
  simp only [h0, inner_zero_left] at h1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)

/-- The macroscopic wave of angles at a natural scale. At the scale zero it is empty. -/
def waveAngle (b : RealTest) (hb : HasCompactSupport (⇑b)) (R : ℕ) : Site →₀ ℝ :=
  if R = 0 then 0 else angle (natScale R) b hb

theorem waveAngle_eq {b : RealTest} (hb : HasCompactSupport (⇑b)) {R : ℕ} (hR : 1 ≤ R) :
    waveAngle b hb R = angle (natScale R) b hb := ite_eq_right (by omega)

theorem move_wave (h : IsFrame E X Y) {b : RealTest} (hb : HasCompactSupport (⇑b)) (R : ℕ) (t : ℝ)
    (σ : SpinConfiguration N) :
    (rotation (Ward.generator (planeRotation X Y) (planeRotation_skew X Y)) (waveAngle b hb R)).move
      t σ = wave E b R t σ := by
  funext x
  refine Subtype.ext ?_
  change (flow _ _ t σ x).val = (swirl E _ (σ x)).val
  rw [flow_apply, rotation_eq_swirl h]
  congr 3
  by_cases hR : R = 0
  · subst hR
    simp [waveAngle]
  · have hR1 : 1 ≤ R := by omega
    rw [waveAngle_eq hb hR1, Joint.angle_apply, Compact.sample_eq hR1, Compact.natScale_val hR1,
      neg_div, Real.rpow_neg (Nat.cast_nonneg R), mul_comm]
    exact (div_eq_mul_inv _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
