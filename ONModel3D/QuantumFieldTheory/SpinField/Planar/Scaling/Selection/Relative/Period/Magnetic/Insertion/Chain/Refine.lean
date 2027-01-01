module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Gauged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The exact count of refined legs cancels the compensating gauge. The marked and ordinary readings share one magnetic character. -/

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
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Letter.Period
open Network.Flow.Joint.Density (Refines Gauged Reading)
open Letter.Period.Magnetic.Print (Character)
open Room (tag)
variable (K : Point 2 → Space J →ₗ[J] J)
    {χ : ℝ → J} (hχ : Character χ) (hL : ∀ x, L (normalize χ x) = L x)
    (hK : ∀ y x, K y (normalize χ x) = K y x)
    {o : F.Tables} {r : ℕ} {N : Tuning κ}
    {η : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient Z M) J}

def intensity (F : Network.Flow.Frame κ) (w : Family) (z : Point 2) :=
  root b L (K z) D z D₁ (F := F) w

def scaled (F : Network.Flow.Frame κ) (w : Family) (g : Sphere) :=
  g.2.val^3 • intensity b L D D₁ K F w g.1

variable {τ : Type} [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {V : Family → ℝ} {s : F.Solvable τ N r o V}
    (hg : Gauged x Z M π χ s.steady η)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width) (hp : F.Paid N F.bound)

include hf hχ hL hK hg hx h₀ hp in
theorem refines : Refines η x Z M π (scaled b L D D₁ K F) N
    (F.climb s.steady N.finer s.fine s.fine') := by
  intro a h hn
  let m := F.touched (tag a)
  let d := F.finer N.finer
  have hc : ∀ z r i, normalize χ (token J (z,d*r,i)) =
      χ d.val • normalize χ (token J (z,r,i)) :=
    fun z r i => normalize_mul χ hχ.mul z d r i
  have hr := Insertion.Tree.Route.Refine.root b D D₁ hL (hK a.2.1) hc a.2.1 hf
    h.proper.legal (F.finer_le N.finer) a.2

  have hv : χ (F.period^N.finer) * χ d.val = 1 :=
    (mul_comm ..).trans (hχ.inv (pow_pos F.period_pos N.finer))
  rw [hg.power hx h₀ _ hp.fine _ _ _,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  unfold scaled intensity root Network.Flow.Frame.yielded tag Network.Flow.Frame.touched
  rw [mul_smul_comm,hr,← mul_assoc,← mul_pow,hv,one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
