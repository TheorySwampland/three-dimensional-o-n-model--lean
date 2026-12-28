module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Stationary

/-! The full signed orbit is unique across different visits with the same stationary data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u v : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : FormalMultilinearSeries ℝ E E}
    {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {G : Potential S U (first T) P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

variable {p q : ℤ → FormalMultilinearSeries ℝ X (E × F)}

/-- A normalized stationary orbit does not mention a family of visits.
In particular it can serve as a reference for unrelated approaches. -/
structure Normalized (T : FormalMultilinearSeries ℝ E E)
    (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (u : F)
    (m : F →L[ℝ] ℝ) (D : F →L[ℝ] X) (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) : Prop where
  solves : Orbit.Solves (left T L u) (right L) (update T L u) p
  centered : ∀ i, p i 0 = 0
  tangent : ∀ i k z, m (p i k z).2 = 0
  pin : (reading E D).compFormalMultilinearSeries (p 0) = FormalMultilinearSeries.id ℝ X 0

theorem normalized [l.NeBot] (hn : Tendsto n l atTop)
    (hr : Compare.Response l n b m D r) (hp : Orbit.Motion l (reading E D) r p)
    (hs : Orbit.Solves (left T L u) (right L) (update T L u) p) :
    Normalized T L u m D p := by
  refine ⟨hs,hp.centered,?_,hp.pin⟩
  intro i k w
  let H := m.comp (ContinuousLinearMap.snd ℝ E F)
  refine tendsto_nhds_unique ((H.continuous.tendsto _).comp (hp.limit i k w))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hr.tangent,hn.eventually_ge_atTop i.natAbs] with s hb hi
  exact (hb _ hi k w).symm

theorem Normalized.restrict (h : Normalized T L u m D p) (v : F) :
    Orbit.Solves (left T L u) (nextLayer E ((baseline L).comp (remove m v)))
      (update T L u) p := by
  refine ⟨h.solves.growth,fun i k z => ?_⟩
  have he : nextLayer E ((baseline L).comp (remove m v)) (p (i+1) k z) =
      right L (p (i+1) k z) := by
    let a := p (i+1) k z
    change (a.1,-baseline L (remove m v a.2)) = (a.1,-baseline L a.2)
    rw [remove_eq (h.tangent (i+1) k z)]
  rw [he,h.solves.equation]

theorem Normalized.unique [CompleteSpace F] [FiniteDimensional ℝ X]
    (hp : Normalized T L u m D p) (hq : Normalized T L u m D q)
    (h : SplitRight G) (hρ : 0 < ρ)
    (hC : ‖(baseline L).comp (remove m v)‖ < 1)
    (hD : Separates G.anchor (feedback L u) ((baseline L).comp (remove m v)) D) :
    p = q := by
  obtain ⟨_,_,hγ,_,_,hK,_,_,hh,hD'⟩ := Coupling.build h hρ hC hD
  exact (hp.restrict v).unique (hq.restrict v) hh.modes (D := reading E D) hD' hγ hK.le
    rfl (hp.pin.trans hq.pin.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
