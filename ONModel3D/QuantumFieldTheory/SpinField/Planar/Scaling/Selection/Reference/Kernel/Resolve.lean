module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

/-! Recover the full stationary posterior equation from the signed two-sided solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

variable {p : ℤ → FormalMultilinearSeries ℝ X (E × F)}

open FormalMultilinearSeries

theorem restore {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {Q : FormalMultilinearSeries ℝ (Layers E F) (E × F)} {m : F →L[ℝ] ℝ} {v : F}
    (h : Orbit.Solves (current A B) (nextLayer E (C.comp (Coupling.remove m v))) Q p)
    (hm : ∀ i k z, m (p i k z).2 = 0) :
    Orbit.Solves (current A B) (nextLayer E C) Q p := by
  refine ⟨h.growth,fun i k z => ?_⟩
  have he : nextLayer E (C.comp (Coupling.remove m v)) (p (i+1) k z) =
      nextLayer E C (p (i+1) k z) := by
    let a := p (i+1) k z
    change (a.1,-C (Coupling.remove m v a.2)) = (a.1,-C a.2)
    rw [Coupling.remove_eq (hm (i+1) k z)]
  rw [← he,h.equation]

theorem pair_zero (hz : ∀ i, p i 0 = 0) (i : ℤ) :
    Orbit.pair p i 0 = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  simp [Orbit.pair,hz]

theorem pair_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : G →L[ℝ] F) (q : FormalMultilinearSeries ℝ (Layers E F) G) (i : ℤ) :
    (D.compFormalMultilinearSeries q).comp (Orbit.pair p i) =
    D.compFormalMultilinearSeries (q.comp (Orbit.pair p i)) := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',FormalMultilinearSeries.comp,
    _root_.sum_apply,map_sum,compAlongComposition_apply]

/-- The next law acted on by the whole posterior gives the present
law. This identity still uses the ordered multilinear coefficients. -/
theorem resolve (h : Orbit.Solves (left T L u) (right L) (update T L u) p)
    (h₀ : baseline L u = u) (hz : ∀ i, p i 0 = 0) (i : ℤ) :
    (product L u).comp (Orbit.pair p i) = constFormalMultilinearSeries ℝ X u +
      (ContinuousLinearMap.snd ℝ E F).compFormalMultilinearSeries (p i) := by
  have hc : (FormalMultilinearSeries.id ℝ (Layers E F) 0).comp (Orbit.pair p i) =
      Orbit.pair p i := id_comp' _ _ 0 (by rw [pair_zero hz]; rfl)
  rw [split T h₀,sum_comp,sum_comp,const_comp,pair_map,pair_map,hc]
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  have he := congrArg Prod.snd (h.equation i k v)
  change -baseline L (p (i+1) k v).2 - (feedback L u (p i k v).1 - (p i k v).2) =
    ((update T L u).comp (Orbit.pair p i) k v).2 at he
  let c := constFormalMultilinearSeries ℝ X u k v
  change c + (feedback L u (p i k v).1 + baseline L (p (i+1) k v).2) +
    ((update T L u).comp (Orbit.pair p i) k v).2 = c + (p i k v).2
  rw [← he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
