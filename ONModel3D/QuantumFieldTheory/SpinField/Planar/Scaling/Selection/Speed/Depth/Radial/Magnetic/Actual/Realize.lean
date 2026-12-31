module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Return

/-! Build the stationary row on the full visit filter directly from
the limits of individual word coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Filter Finset Reference Meet
open scoped Topology

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} [l.NeBot] {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}

theorem realize
    (hb : ∀ k, ∃ a : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in l, ∀ v,
      Test.Spatial ((F s).terms (k+1) v) a (C * ∏ i, ‖v i‖))
    (hw : ∀ k v S x, ∃ c : ℝ, Tendsto
      (fun s => (F s).terms (k+1) v ((Test.tests A).word S x)) l (𝓝 c)) :
    ∃ r : Row (Test.tests A) X, Returns l F r := by
  have hF : BoundedCoeff l (fun s => (F s).terms) := by
    intro n
    cases n with
    | zero =>
      simp only [Row.zero]
      exact Asymptotics.isBigO_zero _ _
    | succ k =>
      obtain ⟨a,C,hC,h⟩ := hb k
      refine Asymptotics.IsBigO.of_bound (Test.factor a * C) ?_
      filter_upwards [h] with s hs
      rw [norm_one,mul_one]
      apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Test.factor_nonneg _) hC)
      intro v
      rw [mul_assoc]
      exact (hs v).norm
  have he (k : ℕ) (v : Fin (k+1) → X) :
      ∃ d, Tendsto (fun s => (F s).terms (k+1) v) l (𝓝 d) := by
    obtain ⟨a,C,_,h⟩ := hb k
    exact Test.realize (h.mono fun _ hs => hs v) (hw k v)
  choose L hd using fun k => Reference.Orbit.limit_map hF (k+1) (he k)
  let R : FormalMultilinearSeries ℝ X (Test.Dual A) :=
    fun n => Nat.casesOn (motive := fun m => X [×m]→L[ℝ] Test.Dual A) n 0 L
  have hu (k : ℕ) (v : Fin (k+1) → X) : R (k+1) v (Test.tests A).one = 0 := by
    refine tendsto_nhds_unique
      (((ContinuousLinearMap.apply ℝ ℝ (Test.tests A).one).continuous.tendsto _).comp (hd k v)) ?_
    exact tendsto_const_nhds.congr' (.of_forall fun s => ((F s).unit k v).symm)
  refine ⟨⟨R,rfl,hu⟩,hb,fun k v S x => ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ ((Test.tests A).word S x)).continuous.tendsto _).comp (hd k v)

theorem Returns.calibrated (h : Returns l F r) {D : Detector A X}
    (he : ∀ k v, ∀ᶠ s in l,
      (F s).forward D (k+1) v = FormalMultilinearSeries.id ℝ X 0 (k+1) v) :
    r.forward D = FormalMultilinearSeries.id ℝ X 0 := by
  funext n
  cases n with
  | zero =>
    rw [forward_zero]
    exact ContinuousMultilinearMap.ext fun v => (FormalMultilinearSeries.id_apply_zero ℝ X 0 v).symm
  | succ k =>
    apply ContinuousMultilinearMap.ext
    intro v
    refine tendsto_nhds_unique
      ((((Test.tests A).cylinders.operator D).continuous.tendsto _).comp (h.limit k v)) ?_
    exact tendsto_const_nhds.congr' ((he k v).mono fun _ hs => hs.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
