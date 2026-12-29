module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! The annular windows stay outside the unit cube under expansion.
Both inversion of exterior windows and a fixed contraction of the
annulus give windows inside the punctured Euclidean unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical QFTInfra.Foundation QFTInfra.CFT
open Planar.Recovery.Layer.Match.Sphere (scale_support)
open Stress.Multiple.Expansion.Window (placeTest placeTest_compact kelvin_acts)
open Stress.Geometry (interaction_radius radius_smul)
open Scaling.Collision (norm_le_radius)

def Cell.weaken {D E : Set (Point 2)} (X : Cell D) (h : D ⊆ E) : Cell E where
  n := X.n
  color := X.color
  test := X.test
  inside i := ⟨(X.inside i).1,(X.inside i).2.trans h⟩
  rule := X.rule
  continuous := X.continuous
  bound := X.bound

theorem annulus_outer : annulus ⊆ outside :=
  fun _ hx => one_lt_two.trans hx.1

theorem Cell.good (X : Cell outside) : X.row.good := by
  intro i
  refine ⟨(X.inside i).1,fun h => ?_⟩
  have ht : 1 < ‖(0 : Point 2)‖ := (X.inside i).2 h
  rw [norm_zero] at ht
  exact not_lt_of_ge zero_le_one ht

theorem Cell.inverted (X : Cell outside) (Δ : ℝ) : (X.row.invert Δ).inside := by
  intro i
  refine ⟨X.good.invert Δ i,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (kelvin_acts Δ).support (X.good i) hy
  have h : 1 < ‖x‖ := (X.inside i).2 hx
  rw [show Critical.Interaction.radius (UniqueCFT.Kelvin.inv x) =
    (Critical.Interaction.radius x)⁻¹ from UniqueCFT.Kelvin.radius_inv ((X.good i).nonzero hx)]
  exact inv_lt_one_of_one_lt₀ (h.trans_le (norm_le_radius x))

def Cell.expand (X : Cell outside) (Δ : ℝ) (s : Spacing) (hs : 1 ≤ s.val) :
    Cell outside where
  n := X.n
  color := X.color
  test := placeTest Δ s 0 ∘ X.test
  inside i := by
    refine ⟨placeTest_compact Δ s 0 (X.inside i).1,fun x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := scale_support Δ s (X.inside i).1 hx
    change 1 < ‖s.val • y‖
    rw [norm_smul,Real.norm_of_nonneg s.property.le]
    exact lt_of_lt_of_le ((X.inside i).2 hy : 1 < ‖y‖) (le_mul_of_one_le_left (norm_nonneg _) hs)
  rule := X.rule
  continuous := X.continuous
  bound := X.bound

theorem Cell.expand_row (X : Cell outside) (Δ : ℝ) (s : Spacing) (hs : 1 ≤ s.val) :
    (X.expand Δ s hs).row = X.row.shrink Δ s := rfl

def small : Spacing := ⟨1/16,by norm_num⟩

private theorem annular_radius {x : Point 2} (hx : x ∈ annulus) : radius x < 16 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 16)).2
  calc
    _ ≤ ∑ _ : Fin 3, ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ < 16^2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hu := pow_lt_pow_left₀ (show ‖x‖ < 91/10 from hx.2) (norm_nonneg _) (by decide : 2 ≠ 0)
      norm_num
      linarith only [hu]

theorem Cell.shrunk (X : Cell annulus) (Δ : ℝ) : (X.row.shrink Δ small).inside := by
  intro i
  refine ⟨(X.weaken annulus_outer).good.shrink Δ small i,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ small (X.inside i).1 hx
  rw [interaction_radius,radius_smul small.property.le]
  change 1/16 * radius y < 1
  linarith only [annular_radius ((X.inside i).2 hy)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
