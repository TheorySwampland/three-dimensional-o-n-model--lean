module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical placement and odd integer approximation of a reflecting wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical QFTInfra.Foundation Scaling
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Bump (mesh)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ : ℝ} {s : Spacing} {X : Row} {u : ℕ}

/-- The wall has half-width `width m * l` in microscopic sites.
Its physical distance is strictly below the inner radius of the
reflected support, even for the smallest cells. -/
theorem radius (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : Spacing, s.val ≤ r →
    ∃ m : ℕ, q ≤ width m ∧ (width m:ℝ) ≤ (s.val^2)⁻¹ ∧
      (s.val^2)⁻¹ ≤ 2 * width m := by
  let N : ℝ := 8+2*q
  have hn : 0 < N := by unfold N; positivity
  have hN : 1 ≤ N := by unfold N; linarith only [Nat.cast_nonneg (α := ℝ) q]
  have hr : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  refine ⟨N⁻¹,inv_pos.mpr hn,hr,fun s hs => ?_⟩
  have hs' := s.property
  let x := (s.val^2)⁻¹
  have hx : 8+2*(q:ℝ) ≤ x := by
    have h₁ : s.val^2 ≤ N⁻¹ := (pow_le_of_le_one hs'.le (hs.trans hr) (by decide : 2 ≠ 0)).trans hs
    exact (le_inv_comm₀ hn (sq_pos_of_pos hs')).mpr h₁
  let m := ⌈x/4⌉₊
  have hu : (m:ℝ) < x/4 + 1 := Nat.ceil_lt_add_one (by unfold x; positivity)
  have hl : x/4 ≤ (m:ℝ) := Nat.le_ceil _
  have he : (width m:ℝ) = 2 * (m:ℝ) + 1 := by unfold width; push_cast; rfl
  refine ⟨m,Nat.cast_le (α := ℝ) |>.mp ?_,?_,?_⟩
  · linarith only [hx,he,hl]
  · change (width m:ℝ) ≤ x
    linarith only [hx,he,hu,Nat.cast_nonneg (α := ℝ) q]
  · change x ≤ _
    linarith only [he,hl]

theorem exponent (hu : 0 < u) (hs : (s.val^2)⁻¹ ≤ 2 * u)
    {p : ℝ} (hp : 0 ≤ p) :
    ((u:ℝ)^p)⁻¹ ≤ (2:ℝ)^p * s.val^(2*p) := by
  have ht := s.property
  have h : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have he : (u:ℝ)⁻¹ ≤ 2 * s.val^2 := by
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos ht)] at hs
    rw [inv_le_iff_one_le_mul₀ h]
    exact hs.trans_eq (by ring)
  refine (Real.inv_rpow h.le p).symm.trans_le ((Real.rpow_le_rpow
    (inv_nonneg.mpr h.le) he hp).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),Real.rpow_mul ht.le,Real.rpow_two]

theorem remote_support (hS : IsRawField S) (hx : X.localCell)
    (hs : s.val ≤ 1) (hu : (u:ℝ) ≤ (s.val^2)⁻¹) (l : ℕ) (Δ : ℝ) :
    DependsOn (fun σ => (X.remote Δ s).apply (sample ν S l σ))
      (box (u*l) : Set Site)ᶜ := by
  intro σ τ he
  refine congrArg X.rule (funext fun i => ?_)
  let f := (X.remote Δ s).test i
  let j := X.color i
  change Letter.Bump.scale ν l * (S (mesh l) σ (componentTest (N := 2) j f)) =
    Letter.Bump.scale ν l * (S (mesh l) τ (componentTest (N := 2) j f))
  refine congrArg (Letter.Bump.scale ν l * ·) (HasSum.unique
    ((hS _).2 σ (componentTest (N := 2) j f)) ?_)
  refine ((hS _).2 τ (componentTest (N := 2) j f)).congr_fun fun x => ?_
  by_cases hh : x ∈ box (u*l)
  · have hn : ‖Stair.point l x‖ < (s.val^2)⁻¹ := by
      have hl : (l:ℝ) < width l := Nat.cast_lt.mpr (by unfold width; omega)
      have hp : 0 < s.val := s.property
      rw [Stair.norm_point,div_lt_iff₀ (Nat.cast_pos.mpr (width_pos l))]
      have ha := mem_box_norm.mp hh
      rw [Nat.cast_mul] at ha
      exact ha.trans_lt ((mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hl (by positivity)))
    have hz : f (location (mesh l) x) = 0 := by
      by_contra h
      exact hn.not_ge (hx.remote_region Δ hs i (subset_tsupport f (Function.mem_support.mpr h)))
    change _ * ⟪(componentTest (N := 2) j f) (location (mesh l) x), (σ x).val⟫_ℝ =
      _ * ⟪(componentTest (N := 2) j f) (location (mesh l) x), (τ x).val⟫_ℝ
    rw [inner_componentTest (N := 2) j,inner_componentTest (N := 2) j,hz,zero_mul,zero_mul]
  rw [he x hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
