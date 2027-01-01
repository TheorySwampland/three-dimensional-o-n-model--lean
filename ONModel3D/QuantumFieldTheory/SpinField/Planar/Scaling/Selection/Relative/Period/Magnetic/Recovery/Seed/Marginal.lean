module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Mask

/-! Exterior tests commute with restriction of finite graph panels along an inclusion of sites. -/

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


open Stress.Fixed.Construction.Mesh.Root (embed)
variable {A : Layout F v u k} {s₀ : Fin k → Site} {Y : Fin k → Finset Site}
    {B : ∀ i, Layout F q v (Y i).card} {c₀ : Fin k → ℝ}
    {d : ℝ} {X : Finset Site} {C : Layout F q u X.card}
    {J : Type} [Fintype J]

variable {D : Finset Site} {T : Layout F q u D.card}
    (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (U : Values n (J → Mass F q))

theorem pair_panel (η : Wide) (f : (↥X → J) → Jet ℂ n)
    (M : Values n (Mass F u →L[ℝ] ℝ)) :
    pair M (panel η hA hq U C f) =
      ∑ z : Fin X.card → J, f (z ∘ X.equivFin) *
        pair M (multiply n (C.product η hA hq) (fun i => letter U (z i))) := by
  rw [panel,pair_vector]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr X.equivFin.symm (Equiv.refl J)) _ _ fun z => ?_
  change _ = f (z ∘ X.equivFin) * pair M (multiply n _ (fun i =>
    letter U (z (X.equivFin (X.equivFin.symm i)))))
  simp only [Equiv.apply_symm_apply]

theorem panel_marginal (g : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (ho : Exterior F u O)
    (hv : ∑ a, letter U a = Power.pure 1 (point η (Initial.Place.blank F q)))
    (e : ↥D → ↥X) (he : Function.Injective e)
    (hc : ∀ i, C.center (X.equivFin (e (D.equivFin.symm i))) = T.center i)
    (hs : ∀ i, C.scale (X.equivFin (e (D.equivFin.symm i))) = T.scale i)
    (f : (↥D → J) → Jet ℂ n) :
    pair (P O) (panel η hA hq U C (fun z => f (z ∘ e))) =
      pair (P O) (panel η hA hq U T f) := by
  let p := X.equivFin ∘ e ∘ D.equivFin.symm
  have hp : Function.Injective p :=
    X.equivFin.injective.comp (he.comp D.equivFin.symm.injective)
  rw [pair_panel,pair_panel]
  symm
  refine Eq.trans ?_ ((masked p hp (letter U) _ hv (C.product η hA hq) (P O)
    (fun z => f (z ∘ D.equivFin))).trans ?_)
  · refine sum_congr rfl fun z _ => congrArg (f (z ∘ D.equivFin) * ·) ?_
    exact (Full.Pad.padded hp C T hc hs hA hq g hr ho (fun i => letter U (z i))).symm
  refine sum_congr rfl fun z _ => congrArg (· * _) (congrArg f ?_)
  funext i
  simp [p]

theorem panel_subset (g : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (ho : Exterior F u O)
    (hv : ∑ a, letter U a = Power.pure 1 (point η (Initial.Place.blank F q)))
    (hc : OnGrid X C d) (ht : OnGrid D T d) (h : D ⊆ X)
    (f : (↥D → J) → Jet ℂ n) :
    pair (P O) (panel η hA hq U C (fun z => f (Meet.Reading.project h z))) =
      pair (P O) (panel η hA hq U T f) := by
  refine panel_marginal hA hq U g hr ho hv (Set.inclusion (show (D : Set Site) ⊆ X from h))
    (Set.inclusion_injective _) ?_ ?_ f
  · intro i
    rw [hc.center,ht.center,Equiv.symm_apply_apply]
  intro i
  exact Subtype.ext ((hc.scale _).trans (ht.scale i).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
