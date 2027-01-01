module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Total
import Mathlib.Tactic.Abel

/-! A wall applies a fixed clearing to the incoming variation, then adds one ordinary and one inverse variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical


open Insertion.Tree.Route (sample physical)
open UniqueCFT.Rigidity.Profile (Vector)
open Weak (Approach)
open scoped Classical
variable {J E : Type} [CommRing J] [Algebra ℝ J] [CommRing E] [Algebra J E]
    {κ : Type} [Fintype κ]

variable (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J))
    {H : Space J →ₗ[J] J} {D₁ : Matrix κ κ J}
    {K : ℕ → Vector → Space J →ₗ[J] J} {C : ℕ → Vector → Matrix κ κ J}
    (hK : ∀ x, Approach Set.univ (fun n y => K n y x) (H x))
    (hC : ∀ i j, Approach Set.univ (fun n y => C n y i j) (D₁ i j))
    {u : ℕ → Vector → Branch (Space J) Sphere} {x : Branch (Space J) Sphere}
    (hu : Track (J := J) u x)
local notation "R₀" => physical b L H D D₁
local notation "R" => (fun n y => physical b L (K n y) D (C n y))
local notation "W" => Space J

include hu hK hC

theorem pass (g : Sphere) {k : ℕ → Vector → Bool} {j : Bool} :
    Track (J := J)
      (fun n y => ((R n y g).wall.pass (k n y) g (u n y)))
      ((R₀ g).wall.pass j g x) := by
  constructor
  · intro n y
    change (R n y g).wall.erase (u n y).base = (R₀ g).wall.erase x.base
    rw [hu.base]
    rfl
  intro V
  let E₀ : Module.End J (Space J) := {(R₀ g).wall.erase with
    map_smul' := fun c v => (R₀ g).erase_smul v c}
  change Approach Set.univ (fun n y => V (E₀ (u n y).total +
      -(∑ i, (∑ l, Book.entry D i l *
        K n y (b.rear J g l * (u n y).base)) • b.front J g i) +
      ∑ i, (∑ l, C n y i l * L (b.rear J g l * (u n y).base)) • b.front J g i))
    (V (E₀ x.total +
      -(∑ i, (∑ l, Book.entry D i l * H (b.rear J g l * x.base)) • b.front J g i) +
      ∑ i, (∑ l, D₁ i l * L (b.rear J g l * x.base)) • b.front J g i))
  simp only [hu.base,← sub_eq_add_neg,map_add,map_sub,map_sum,map_smul,smul_eq_mul]
  have hm i := Approach.sum univ (fun l _ =>
    (hK (b.rear J g l * x.base)).left (Book.entry D i l))
  have hi i := Approach.sum univ (fun l _ =>
    (hC i l).right (L (b.rear J g l * x.base)))
  exact ((hu.test (V.comp E₀)).sub
    (Approach.sum univ fun i _ => (hm i).right (V (b.front J g i)))).add
    (Approach.sum univ fun i _ => (hi i).right (V (b.front J g i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
