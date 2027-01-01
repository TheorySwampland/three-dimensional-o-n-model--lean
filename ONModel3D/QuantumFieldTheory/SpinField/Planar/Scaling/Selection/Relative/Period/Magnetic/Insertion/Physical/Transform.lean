module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Template

/-! The same total has two weak limits. Differentiation gives the
printed derivative, while the mark decomposition gives the root and every edge. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Network Network.Flow
open Insertion.Tree
open Insertion.Tree.Route (Test Adjacent)
open Insertion.Weak (Approach)
open Flow.Mark (Book token)
open Flow.Room (markSet mem_markSet Proper)
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Arc (Jet)
open Filter MeasureTheory
open scoped Classical

variable {κ : Type} [Fintype κ] {n : ℕ} {F : Network.Flow.Frame κ}
    {b : Book κ} {V H : Route.Test n} {W : Route.Test (n+1)}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D₁ : Matrix κ κ (Jet ℂ n)}
    {K : ℕ → Vector → Route.Test n} {C : ℕ → Vector → Matrix κ κ (Jet ℂ n)}
    {X : Family → Jet ℂ (n+1)} {v : Family}

local notation "R₀" => (fun l y => Template.read V (K l y))
local notation "r₀" => (fun l y => Route.sample b V (K l y) D (C l y) y F v)

theorem compare_limits (hf : Fit F) (hv : Proper F v)
    (hw : b.Printed W D' F X) (ha : Route.Adjacent W V H) (hd : Route.Dual D' D D₁)
    (hK : ∀ z, Approach Set.univ (fun l y => K l y z) (H z))
    (hC : ∀ i j, Approach Set.univ (fun l y => C l y i j) (D₁ i j))
    {A : Jet ℂ n} {E : ℕ → Jet ℂ n}
    (hA : Approach Set.univ (fun l y => (R₀ l y).root (r₀ l y)) A)
    (hE : ∀ m, IsMark v m →
      Approach Set.univ (fun l y => (R₀ l y).edge (r₀ l y) (markSphere F.ratio v m)) (E m)) :
    Jet.dot n (X v) = A + ∑ m ∈ markSet v, E m := by
  have hT := Clip.total_limit b V D hK hC hf v
  rw [Route.total_printed b 0 ha hd hf hv.legal hw hv.tuned] at hT
  have hsum := Approach.sum (markSet v)
    (F := fun m l y => (R₀ l y).edge (r₀ l y) (markSphere F.ratio v m))
    (z := E) (fun m hm => hE m (mem_markSet.mp hm))
  refine hT.unique ((hA.add hsum).congr (Eventually.of_forall fun l =>
    ae_of_all _ fun y => ?_))
  exact (Route.decomposition (Route.physical b V (K l y) D (C l y)) (token (Jet ℂ n)) y
    (Flow.Room.of_fit hf) hv.legal (R₀ l y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
