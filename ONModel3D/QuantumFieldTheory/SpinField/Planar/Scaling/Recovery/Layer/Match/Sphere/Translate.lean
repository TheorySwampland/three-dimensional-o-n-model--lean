module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Form
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Translate a row to a disjoint unit ball, then reflect it
back inside the punctured unit ball. This operation preserves
the ordinary second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open MeasureTheory Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (placeTest_support kelvin_acts width)
open Stress (ConformalLaw)
open Scaling.Collision (norm_le_radius)

def translate (X : Row) (Δ : ℝ) (p : Point 2) := X.move Δ unit p

def bounce (X : Row) (Δ : ℝ) (p : Point 2) := (X.translate Δ p).invert Δ

variable {X : Row} {p : Point 2} {μ : FieldLaw 2} {Δ : ℝ}

theorem translate_translate (X : Row) (Δ : ℝ) (p q : Point 2) :
    (X.translate Δ p).translate Δ q = X.translate Δ (p + q) := by
  have hw : width unit unit = unit := Subtype.ext (one_mul _)
  rw [translate,translate,move_move,hw]
  simp only [unit,one_smul,translate]

theorem translate_zero (X : Row) (Δ : ℝ) : X.translate Δ 0 = X := X.shrink_unit Δ

theorem shrink_translate (X : Row) (Δ : ℝ) (p : Point 2) (s : Spacing) :
    (X.translate Δ p).shrink Δ s = (X.shrink Δ s).translate Δ (s.val • p) := by
  have hw : width unit s = width s unit := Subtype.ext (mul_comm _ _)
  rw [shrink,translate,translate,shrink,move_move,move_move,hw,smul_zero,zero_add,add_zero]

theorem inside.exterior (hx : X.inside) (Δ : ℝ) (hp : 2 ≤ ‖p‖)
    (i : X.index) {y : Point 2} (hy : y ∈ tsupport ⇑((X.translate Δ p).test i)) :
    1 < ‖y‖ := by
  obtain ⟨x,hx',he⟩ := placeTest_support Δ unit p (hx i).1.1 hy
  have h := (norm_le_radius x).trans_lt ((hx i).2 x hx')
  have ht := norm_sub_le y x
  have he' : y - x = p := by rw [← he]; simp [unit]
  rw [he'] at ht
  linarith only [hp,h,ht]

theorem inside.translate_good (hx : X.inside) (Δ : ℝ) (hp : 2 ≤ ‖p‖) :
    (X.translate Δ p).good := by
  intro i
  refine ⟨hx.good.compact.move Δ unit p i,fun h => ?_⟩
  have ht := hx.exterior Δ hp i h
  rw [norm_zero] at ht
  exact not_lt_of_ge zero_le_one ht

theorem inside.bounce (hx : X.inside) (Δ : ℝ) (hp : 2 ≤ ‖p‖) :
    (X.bounce Δ p).inside := by
  have hg := hx.translate_good Δ hp
  intro i
  refine ⟨hg.invert Δ i,?_⟩
  intro y hy
  obtain ⟨x,hx',rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  have hr := (hx.exterior Δ hp i hx').trans_le (norm_le_radius x)
  rw [show Critical.Interaction.radius (UniqueCFT.Kelvin.inv x) =
    (Critical.Interaction.radius x)⁻¹ from UniqueCFT.Kelvin.radius_inv ((hg i).nonzero hx')]
  exact inv_lt_one_of_one_lt₀ hr

theorem square.bounce (hs : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.inside)
    (hp : 2 ≤ ‖p‖) : (X.bounce Δ p).square μ :=
  (hs.move hc hx.good.compact unit p).invert hc (hx.translate_good Δ hp)

theorem pair_bounce (hc : ConformalLaw μ Δ) (hx : X.inside) (hp : 2 ≤ ‖p‖) :
    pair μ (X.bounce Δ p) (X.bounce Δ p) = pair μ X X :=
  ((pair_move hc hx.good.compact hx.good.compact unit p).trans
    (pair_invert hc (hx.translate_good Δ hp) (hx.translate_good Δ hp))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
end
