module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Commute the finite free-algebra expansion with each coefficient integral. Multiplication by a formal scalar uses only the finitely many lower coefficients, all supported on the same bounded cell family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


def site (c : Site) : Space Direction →ₗ[Direction] Direction :=
  Cut.Free.functional (fun w => product F mark U V s j x y g w c)

theorem site_word (c : Site) :
    site F mark U V s j x y g c (w.map (token Direction)).prod = product F mark U V s j x y g w c := by
  simpa only [site,Flow.Mark.token,Function.comp_id,Multiset.map_id] using
    Cut.Free.functional_product (fun w => product F mark U V s j x y g w c) id w

local notation "a" => Subtype.val (Signal.step F j)
local notation "H" => site F mark U V s j x y g
local notation "D" => sphere F N mark U V s j x y g

theorem integrable_site (X : Space Direction) (k : ℕ) :
    IntegrableOn (fun z => (a^3)⁻¹*coeff k (H (address a 0 z) X)) (region F N g) :=
  integrable F N g (Signal.step F j) (fun c => (a^3)⁻¹*coeff k (H c X))

set_option maxHeartbeats 1800000 in
theorem interchange (X : Space Direction) (k : ℕ) :
    coeff k (D X) = ∫ z in region F N g, (a^3)⁻¹ * coeff k (H (address a 0 z) X) := by
  induction X using AddMonoidAlgebra.induction_on generalizing k with
  | of w =>
    change coeff k (D (AddMonoidAlgebra.single w 1)) =
      ∫ z in region F N g, (a^3)⁻¹ *
        coeff k (H (address a 0 z) (AddMonoidAlgebra.single w 1))
    simp only [sphere,site,Cut.Free.functional_single,one_mul]
    exact coefficient F N mark U V s j x y g w k
  | add X Y hx hy =>
    simp only [map_add,mul_add]
    rw [hx,hy,integral_add (integrable_site F N mark U V s j x y g X k)
      (integrable_site F N mark U V s j x y g Y k)]
  | smul r X hx =>
    simp only [map_smul,smul_eq_mul,coeff_mul,Finset.mul_sum]
    have hi (u : ℕ × ℕ) : IntegrableOn (fun z => (a^3)⁻¹ *
        (coeff u.1 r * coeff u.2 (H (address a 0 z) X))) (region F N g) :=
      integrable F N g (Signal.step F j) (fun c => (a^3)⁻¹ * (coeff u.1 r * coeff u.2 (H c X)))
    rw [integral_finsetSum _ fun u _ => hi u]
    refine sum_congr rfl fun u _ => ?_
    rw [hx,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
