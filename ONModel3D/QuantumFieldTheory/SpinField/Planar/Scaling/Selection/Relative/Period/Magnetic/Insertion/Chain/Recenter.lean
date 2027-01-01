module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.ScaleBack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Convert the shifted outer shell and the contact shell to the coordinates of their first crossing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)

open Joint.Density
open Joint.Density.Annulus (total Total remote outer output far wrapped crown)
open Insertion.Tree.Route.Affine (Covariant)
open scoped Matrix
variable (K : Point 2 → Space J →ₗ[J] J)
    {N : Tuning κ} {n j : ℕ}
    {Z : Family → J} (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (p₀ : Slot.Placement F (1/3)) (hK : Covariant K)
local notation "A" => Matrix.of (Book.entry D)
local notation "Q" => (F.ratio.val)

open Joint.Density.Annulus (socket)
open Network.Flow.Frame (unit)
local notation "U" => Network.Flow.Frame.unit
local notation "r" => F.period^N.hollow

omit [Fintype κ] in
theorem unit_position (p : Sphere) : Book.position p U = p :=
  Prod.ext (by change p.2.val • (0 : Point 2) + p.1 = p.1; rw [smul_zero,zero_add])
    (Subtype.ext (mul_one _))

omit [Fintype κ] in
theorem exterior_band (w : Family) (g : Sphere) (n : ℕ) :
    remote F N (w,g) n = band g.1 (g.2.val*r*Q^n) (g.2.val*r*Q^(n+1)) := rfl

omit [Fintype κ] in
theorem exterior_unit (n : ℕ) :
    outer F N n = band 0 (1*r*Q^(n+1)) (1*r*Q^(n+1+1)) := rfl

omit [Fintype κ] in
theorem socket_unit (k : Fin F.ends.count) (n : ℕ) :
    remote F N (socket F k) n = outer F N n := by
  rw [Joint.Density.Annulus.socket,exterior_band,exterior_unit]
  change band 0 (Q*1*r*Q^n) (Q*1*r*Q^(n+1)) = _
  simp only [pow_succ,mul_one,one_mul]
  exact congrArg₂ (band 0) (by ac_rfl) (by ac_rfl)

omit [Fintype κ] in
theorem recenter {w : Family} {g : Sphere} (hj : j < n)
    {f : Point 2 → J} {v : J}
    (hu : Total (outer F N (n-(j+1))) f v)
    {h : Point 2 → J}
    (he : ∀ z, (sphere F.ratio g j).2.val^3 • h (g.1 + (sphere F.ratio g j).2.val • z) = f z) :
    Total (remote F N (w,g) n) h v := by
  rw [exterior_unit] at hu
  have ht := Weak.translate (sphere F.ratio g j).2.property g.1 _ _ hu he
  have ha (m : ℕ) : (sphere F.ratio g j).2.val * (1*r*Q^m) = g.2.val*r*Q^(j+m) := by
    change (g.2.val*Q^j)*(1*r*Q^m) = _
    rw [pow_add,one_mul]
    ac_rfl
  rw [exterior_band]
  rwa [ha,ha,show j + (n-(j+1)+1) = n by omega,
    show j + (n-(j+1)+1+1) = n+1 by omega] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
