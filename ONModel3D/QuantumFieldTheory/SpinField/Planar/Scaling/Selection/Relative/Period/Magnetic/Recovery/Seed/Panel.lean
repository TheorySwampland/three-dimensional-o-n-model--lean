module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Distribute

/-! Combine independent weighted letter panels, retaining the original lattice indexing after placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {m : Fin k → ℕ} {t : ℕ} {O : Family}



variable {A : Type} [Fintype A] {D : Fin k → Finset Site} {X : Finset Site}

def panel (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (A → Mass F q)) (L : Layout F q u X.card)
    (f : (↥X → A) → Jet ℂ n) : Values n (Mass F u) :=
  vector f fun y => multiply n (L.product η hA hq)
    (fun i => letter U (y (X.equivFin.symm i)))

def indexSlots (e : (Σ i, ↥(D i)) ≃ ↥X) :
    (Σ i, Fin (D i).card) ≃ Fin X.card :=
  (Equiv.sigmaCongrRight (fun i => (D i).equivFin.symm)).trans (e.trans X.equivFin)

def rowsAt (e : (Σ i, ↥(D i)) ≃ ↥X) (A : Type) :
    (↥X → A) ≃ (∀ i, ↥(D i) → A) where
  toFun σ i j := σ (e ⟨i,j⟩)
  invFun τ l := τ (e.symm l).1 (e.symm l).2
  left_inv σ := funext fun l => congrArg σ (e.apply_symm_apply l)
  right_inv τ := by
    funext i j
    exact congrArg (fun l : Σ i, ↥(D i) => τ l.1 l.2) (e.symm_apply_apply ⟨i,j⟩)

variable (e : (Σ i, ↥(D i)) ≃ ↥X)
    (L : Layout F v u k) (B : ∀ i, Layout F q v (D i).card) (C : Layout F q u X.card)
    (hc : ∀ i j, compose (frameAt L i) (frameAt (B i) j) = frameAt C (indexSlots e ⟨i,j⟩))
    (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hq : q < 1/2) (hv : v < 1/2) (ho : Exterior F u O)

include hc p hr ho in
theorem panel_chain (U : Values n (A → Mass F q))
    (f : ∀ i, (↥(D i) → A) → Jet ℂ n) :
    pair (P O) (multiply n (L.product η hA hv) (fun i => panel η hA hq U (B i) (f i))) =
    pair (P O) (panel η hA hq U C
      (fun y : ↥X → A => ∏ i, f i (fun j => y (e ⟨i,j⟩)))) := by
  unfold panel
  rw [multiply_vector,pair_vector,pair_vector]
  symm
  refine Fintype.sum_equiv (rowsAt e A) _ _ fun y => ?_
  refine congrArg ((∏ i, f i (fun j => y (e ⟨i,j⟩))) * ·) ?_
  let W (i) := letter U (y (X.equivFin.symm i))
  refine (regroup (indexSlots e) L B C hc p hr hA hq hv ho W).symm.trans ?_
  have he (i : Fin k) (j : Fin (D i).card) :
      W (indexSlots e ⟨i,j⟩) = letter U (rowsAt e A y i ((D i).equivFin.symm j)) := by
    unfold W
    change letter U (y (X.equivFin.symm (X.equivFin (e ⟨i,(D i).equivFin.symm j⟩)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
