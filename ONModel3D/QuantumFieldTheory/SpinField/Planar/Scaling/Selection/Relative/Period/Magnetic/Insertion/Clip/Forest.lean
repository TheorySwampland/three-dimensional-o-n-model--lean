module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Total
import Mathlib.Tactic.Abel

/-! The weak limit commutes with the forest of a fixed diagram, independently of all intermediate choices of root. -/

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

open Critical (Spacing)
open Insertion.Tree.Route (rule)
open Insertion.Tree (states solves)
open Network.Flow.Mark.Tree (product branch_induction mem_children nodes)

include hK hC

include hu in
theorem serial (q : Spacing) (g : Sphere) (m : ℕ) :
    Track (J := J)
      (fun n y => packet (R n y) q y g (u n y) m)
      (packet R₀ q 0 g x m) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    exact pass b L D hK hC ih (sphere q g m) (j := hit 0 (sphere q g m))
      (k := fun _ y => hit y (sphere q g m))

include hu in
theorem step (q : Spacing) (i : Item) :
    Track (J := J)
      (fun n y => rule (R n y) (token J) q y i (u n y))
      (rule R₀ (token J) q 0 i x) := by
  rcases i with i|⟨z,r,m⟩
  · exact (Track.leaf (token J i)).mul hu
  exact serial b L D hK hC hu q (z,r) (m+1)

theorem forest_limit {F : Network.Flow.Frame κ} (hf : Fit F) (w : Family) :
    Track (J := J)
      (fun n y => sample b L (K n y) D (C n y) y F w)
      (sample b L H D D₁ 0 F w) := by
  let r n y := rule (R n y) (token J) F.ratio y
  let r₀ := rule R₀ (token J) F.ratio 0
  let v i n y := states (r n y) F.protect F.ratio.val (nodes w) i
  let v₀ := states r₀ F.protect F.ratio.val (nodes w)
  have hv : ∀ i ∈ nodes w, Track (J := J) (v i) (v₀ i) := by
    refine branch_induction hf.one F.ratio_ge fun i hi ih => ?_
    have hn (n y) : v i n y = r n y i (product F.protect F.ratio.val (nodes w)
        (fun j => v j n y) (some i)) := solves _ hf.one F.ratio_ge _ hi
    have hl : v₀ i = r₀ i (product F.protect F.ratio.val (nodes w) v₀ (some i)) :=
      solves _ hf.one F.ratio_ge _ hi
    rw [funext (fun n => funext (hn n)),hl]
    exact step b L D hK hC (Track.prods _ (f := v) (g := v₀) ih) F.ratio i
  exact Track.prods _ (f := v) (g := v₀) (fun i hi => hv i (mem_children.mp hi).1)

theorem total_limit {F : Network.Flow.Frame κ} (hf : Fit F) (w : Family) :
    Approach Set.univ
      (fun n y => (Template.read L (K n y)).total (sample b L (K n y) D (C n y) y F w))
      ((Template.read L H).total (sample b L H D D₁ 0 F w)) := by
  have hh := forest_limit b L D hK hC hf w
  simp only [Insertion.Tree.Reading.total,hh.base]
  exact (hK _).add (hh.test L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
