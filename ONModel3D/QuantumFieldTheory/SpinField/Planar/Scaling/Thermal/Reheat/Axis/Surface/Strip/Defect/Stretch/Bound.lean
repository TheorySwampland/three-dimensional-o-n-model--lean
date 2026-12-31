module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Pairing

/-! Remove the measured thermal segment while retaining both boundary weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Inner (Family middle)
open Equator.Loop.Time.Light.Slab.Chess (openPath)
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (spread horizontal lowerSite upperSite lastSite retain)
open Strip.Board.Space (openEdge cylinder cover strip)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Classical

variable (β : Length.Band)

open Equator.Loop.Time.Light.Slab.Inner.Stretch (quad quad_kernel quad_sum quad_bound)

theorem cover_entry (n : ℕ) (T d u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (F : Family n) (p q : Space.Label n T.val d) :
    let P := (strip β n T d).map Complex.ofReal
    quad (P^l * Strip.Inner.operator β F T d h (leg β n T d) * P^l) (retain p) (retain q) =
      ∑ U : Space.Rect n T.val d u,
        ((cylinder β U * cover β p (horizontal U false) * cover β q (horizontal U true) : ℝ) : ℂ) *
          Strip.Inner.value β F T d h (middle n T d u h l he U) := by
  dsimp only
  rw [quad_kernel _ (X := Space.Rect n T.val d u) (cylinder β)
    (fun U => openEdge β (horizontal U false)) (fun U => openEdge β (horizontal U true))
    (fun U => Strip.Inner.value β F T d h (middle n T d u h l he U)) (entry β n T d u h l he F)]
  simp only [Strip.Board.Space.attach]

/-- Remove a marked middle section from a cylindrical slab. The two
unmarked margins then meet at their common virtual face, with no
change in the boundary data. -/
theorem stretch (n : ℕ) (T d u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (b₀ : ℕ+) (hb : b₀.val = 2*l)
    {S : Type} [Fintype S] (A : S → Space.Label n T.val d) (w : S → ℝ)
    (F : Family n) {B : ℝ} (hB : 0 ≤ B)
    (hop : ∀ {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I (Flat.Layer n T (2*d)) ℂ),
      Gᴴ * G = Strip.Flat.layer β n T (2*d) → ‖Strip.Inner.operator β F T d h G‖ ≤ B) :
    ‖∑ p, ∑ q, ((w p * w q : ℝ) : ℂ) * ∑ U : Space.Rect n T.val d u,
      ((cylinder β U * cover β (A p) (horizontal U false) * cover β (A q) (horizontal U true) : ℝ) : ℂ) *
        Strip.Inner.value β F T d h (middle n T d u h l he U)‖ ≤
      B * ∑ p, ∑ q, w p * w q * ∑ U : Space.Rect n T.val d b₀,
        cylinder β U * cover β (A p) (horizontal U false) * cover β (A q) (horizontal U true) := by
  let f := fun p => retain (A p)
  have ht := quad_bound (strip β n T d) (Strip.Board.Space.strip_data β n T d).1.isHermitian
    (Strip.Inner.operator β F T d h (leg β n T d)) (fun i => ∑ p, w p * f p i) l hB
    (hop (leg β n T d) (leg_gram β n T d))
  rw [quad_sum _ w f, Space.pairing_sum _ w w f f, ← hb] at ht
  simpa only [f,cover_entry β n T d u h l he F,Strip.Board.Space.strip_cover β n T d b₀] using ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch
end
