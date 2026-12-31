module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Direction

/-! Identify the complete stationary chart from limits of finite
directional laws. The experiment is the same one that supplies the
stationary equation and the detector drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray

open Filter Finset Module Reference Meet Meet.Posterior
open Word.Arm (Sampling)
open scoped Classical Topology

variable {A X ι : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {l : Filter ℕ} {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}
    {c N : ℕ} {K : Channel c A} {q : Letters A} {D : Detector A X}
    {z : ℕ → ℤ → Letters A} {p : Letter.Pattern A → MvPowerSeries ι ℝ}

structure Aligned (l : Filter ℕ) (z : ℕ → ℤ → Letters A) (b : Basis ι ℝ X)
    (D : Detector A X) (p : Letter.Pattern A → MvPowerSeries ι ℝ)
    (G : ∀ j, ℕ → X → Reverse.Row A (S j)) : Prop where
  priced : Ray.priced l (fun j => z j 0) G
  graded : ∀ k, ∀ᶠ j in l, Ray.graded (k+1) (G j k)
  calibrated : ∃ N : ℕ, ∃ hN : D.sites ⊆ box N, ∃ hs : ∀ j, N ≤ S j,
    ∀ k, ∀ᶠ j in l, ∀ x, Reverse.center D hN (hs j) (G j k x) = if k+1 = 1 then x else 0
  limit : ∀ k x (t : Letter.Pattern A),
    Tendsto (fun j => Reverse.extend (G j k (b.equivFunL.symm x)) ((Test.tests A).word t.1 t.2))
      l (𝓝 (Chart.direction (p t) (k+1) x))

theorem Aligned.stationary [l.NeBot] (h : Aligned l z b D p G)
    (e : Letter.Experiment K b D p q) (u : ∀ k, Sampling X (k+1)) :
    ∃ r, Row.Returns l (fun j => row u (G j)) r ∧
      r.forward D = FormalMultilinearSeries.id ℝ X 0 ∧
      (∀ x, first (r.forward (D.pull K)) x = x) ∧ Chart.words b q r = p := by
  obtain ⟨r,hr⟩ := returning u h.priced (by
    intro k x _ T y
    have ht := h.limit k (b.equivFunL x) ⟨T,y⟩
    rw [ContinuousLinearEquiv.symm_apply_apply] at ht
    exact ⟨_,ht⟩)
  obtain ⟨N,hN,hs,hc⟩ := h.calibrated
  have hd := calibrated_limit u h.priced hr hN hs h.graded hc
  have hp : Chart.words b q r = p := by
    refine Chart.word_match b e.origin ?_
    intro t k x
    refine tendsto_nhds_unique (hr.words k (fun _ => b.equivFunL.symm x) t.1 t.2)
      ((h.limit k x t).congr' ?_)
    filter_upwards [h.priced.unit k,h.graded k] with j hj hg
    exact congrArg (fun d : Test.Dual A => d ((Test.tests A).word t.1 t.2))
      (diagonal u (G j) hj hg _).symm
  exact ⟨r,hr,hd,Chart.tangent e hd hp,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray
end
