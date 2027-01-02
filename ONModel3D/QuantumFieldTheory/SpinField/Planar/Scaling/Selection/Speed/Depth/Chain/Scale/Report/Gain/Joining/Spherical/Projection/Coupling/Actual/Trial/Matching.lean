module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Reserve

/-! Equal priority, area and destination data give literally equal
measurable sets after any bijection of the protected labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Finset

variable {I A : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {d : A → Set Atlas.Space} {r : A → ℝ} {c : A → I}
    {x : Atlas.Space} {i j : I} {a b : A}

variable {B : Type} {d' : B → Set Atlas.Space} {r' : B → ℝ} {c' : B → I}

theorem reserve_subset (e : A ≃ B) (hd : ∀ a, d a = d' (e a))
    (hr : ∀ a, r a = r' (e a)) (hc : ∀ a, c a = c' (e a)) :
    reserve s d r c i ⊆ reserve s d' r' c' i := by
  intro x hx
  rw [mem_reserve] at hx ⊢
  rcases hx with ⟨hs,h⟩|⟨a,ha,h⟩
  · refine .inl ⟨hs,?_⟩
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← hd]
    exact h a
  refine .inr ⟨e a,(hc a).symm.trans ha,?_,?_⟩
  · rw [← hd]
    exact h.1
  intro b
  obtain ⟨j,rfl⟩ := e.surjective b
  rw [← hd,← hr,← hr,← hc,← hc]
  exact h.2 j

theorem reserve_reindex (s : I → Set Atlas.Space) (e : A ≃ B) (hd : ∀ a, d a = d' (e a))
    (hr : ∀ a, r a = r' (e a)) (hc : ∀ a, c a = c' (e a)) :
    reserve s d r c = reserve s d' r' c' := by
  funext i
  refine Set.Subset.antisymm (reserve_subset e hd hr hc) (reserve_subset e.symm ?_ ?_ ?_)
  · intro b
    rw [hd,e.apply_symm_apply]
  · intro b
    rw [hr,e.apply_symm_apply]
  intro b
  rw [hc,e.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
