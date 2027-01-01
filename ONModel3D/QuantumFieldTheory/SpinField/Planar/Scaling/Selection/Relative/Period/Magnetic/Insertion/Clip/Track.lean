module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Total
import Mathlib.Tactic.Abel

/-! Track the constant component and weak total variation of each branch at every finite cutoff. -/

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

structure Track (u : ℕ → Vector → Branch E Sphere) (x : Branch E Sphere) : Prop where
  base : ∀ n y, (u n y).base = x.base
  test : ∀ L : E →ₗ[J] J, Approach Set.univ (fun n y => L (u n y).total) (L x.total)

namespace Track

variable {u v : ℕ → Vector → Branch E Sphere} {x z : Branch E Sphere}

theorem leaf (e : E) : Track (J := J) (fun _ _ => Branch.leaf e) (Branch.leaf e) := by
  refine ⟨fun _ _ => rfl,fun L => ?_⟩
  change Approach Set.univ (fun _ _ => L 0) (L 0)
  rw [map_zero]
  exact Approach.zero

theorem mul (hu : Track (J := J) u x) (hv : Track (J := J) v z) :
    Track (E := E) (J := J) (fun n y => u n y * v n y) (x*z) := by
  constructor
  · intro n y
    exact congrArg₂ (· * ·) (hu.base n y) (hv.base n y)
  intro L
  change Approach Set.univ (fun n y => L ((u n y).total * (v n y).base +
    (u n y).base * (v n y).total)) (L (x.total*z.base + x.base*z.total))
  simp only [hu.base,hv.base,map_add]
  exact (hu.test (L.comp (LinearMap.mulRight J z.base))).add
    (hv.test (L.comp (LinearMap.mulLeft J x.base)))

theorem prods {ι : Type} (s : Finset ι) {f : ι → ℕ → Vector → Branch E Sphere} {g : ι → Branch E Sphere}
    (h : ∀ i ∈ s, Track (J := J) (f i) (g i)) :
    Track (J := J) (fun n y => ∏ i ∈ s, f i n y) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact leaf (1 : E)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
