module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word

/-! The translated physical observable agrees in ordinary
L² with the placement of its normalized window block. This
identity holds for either side of the radial sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Critical.Interaction (radius)
open Model (ball)
open scoped Topology Classical RealInnerProductSpace

variable {n : ℕ} {x : Config 2 n} {ψ : RealTest} {μ : FieldLaw 2} {ε : ℝ}

open Stress.Shear.Net.Window (unitTest unit_apply)
open Annulus.Symmetry.Physical.Translation (test)

open Stress.Multiple.Expansion.Window (Block placeTest Valid window)
open Stress.Shear.Net.Window (raw place_unit)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

include s in
theorem mem (ψ : RealTest) (i : Fin n → Site) (l : Fin n → Fin 2) :
    MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure :=
  Stress.Shear.Net.Law.memLp_product s.regular.products
    (fun j => Reference.translate (i j) (componentTest (l j) ψ))

theorem placed_slot (Δ : ℝ) (ψ : RealTest) (N : ℕ) (i : Site) (l : Fin 2) :
    componentTest (N := 2) l (placeTest Δ (ball N) 0 (density Δ ψ N i)) =
      ((ball N).val^Δ / (∫ x, ψ x)) • Reference.translate i (componentTest l ψ) := by
  rw [density,map_smul,place_unit]
  apply SchwartzMap.ext
  intro x
  erw [componentTest_apply,smul_apply,smul_assoc]
  rfl

theorem scaled_word (ψ : RealTest) (N : ℕ) (i : Fin n → Site) (l : Fin n → Fin 2)
    (h : MemLp (magnetic ψ l i) 2 (normalizedLaw Q).toMeasure) :
    ((ball N).val^Δ / (∫ x, ψ x))^n • h.toLp _ =
    raw s.regular.products
      ((Block.mk n l (fun j => density Δ ψ N (i j))).place Δ (ball N) 0) := by
  let a := (Block.mk n l (fun j => density Δ ψ N (i j))).place Δ (ball N) 0
  let c := (ball N).val^Δ / (∫ x, ψ x)
  apply Lp.ext
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [h.coeFn_toLp,Stress.Shear.Net.Law.product_ae s.regular.products a.tests]
    with ω hω he
  change c^n * h.toLp _ ω = _
  rw [hω]
  refine Eq.trans ?_ he.symm
  change c^n * (∏ k, ω (Reference.translate (i k) (componentTest (l k) ψ))) =
    ∏ k : Fin n, ω (componentTest (l k) (placeTest Δ (ball N) 0 (density Δ ψ N (i k))))
  simp_rw [placed_slot,map_smul,smul_eq_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end
