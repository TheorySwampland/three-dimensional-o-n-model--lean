module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Pairing

/-! # Removing a marked central slab between equal unmarked margins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Recovery.Plane.Balance.Heat.Board
open Space (strip retain horizontal cylinder cover)
open Stretch (leg)

/-- Remove a marked middle section from a cylindrical slab. The two
unmarked margins then meet at their common virtual face, with no
change in the boundary data. -/
theorem stretch (n : ℕ) (T d u : ℕ+) (h l : ℕ) (he : u.val = l+(h+1)+l)
    (b₀ : ℕ+) (hb : b₀.val = 2*l)
    {S : Type} [Fintype S] (A : S → Space.Label n T.val d) (w : S → ℝ)
    (F : Family n) {B : ℝ} (hB : 0 ≤ B)
    (hop : ∀ {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I (Flat.Layer n T (2*d)) ℂ),
      Gᴴ * G = Flat.layer n T (2*d) → ‖F.operator T d h G‖ ≤ B) :
    ‖∑ p, ∑ q, ((w p * w q : ℝ) : ℂ) * ∑ U : Space.Rect n T.val d u,
      ((cylinder U * cover (A p) (horizontal U false) * cover (A q) (horizontal U true) : ℝ) : ℂ) *
        F.value T d h (middle n T d u h l he U)‖ ≤
      B * ∑ p, ∑ q, w p * w q * ∑ U : Space.Rect n T.val d b₀,
        cylinder U * cover (A p) (horizontal U false) * cover (A q) (horizontal U true) := by
  let f := fun p => retain (A p)
  have ht := Stretch.quad_bound (strip n T d) (Space.strip_data n T d).1.isHermitian
    (F.operator T d h (leg n T d)) (fun i => ∑ p, w p * f p i) l hB
    (hop (leg n T d) (Stretch.leg_gram n T d))
  rw [Stretch.quad_sum _ w f, Space.pairing_sum _ w w f f, ← hb] at ht
  simpa only [f,Stretch.cover_entry n T d u h l he F,Space.strip_cover n T d b₀] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
