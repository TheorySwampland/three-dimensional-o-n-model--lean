module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Analytic

/-! A local potential on the physical detector coordinates. The
finite marked tests fix both the sign and the size of the pairing.
One analytic replacement and one potential work on the whole
neighborhood, before the visiting sequence is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Experiment

open Reference IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Dependent scalar residual)
open scoped Topology

variable {A ι X α : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {T : Terminal.Observation ι α} {G : X →L[ℝ] X →L[ℝ] ℝ}

theorem potential (h : Experiment K b D p q)
    (hr : Responds K p (force K b D p) T) (hg : Scale.OneLoss T)
    (ht : Balanced K q p (force K b D p) h.zero (fun i j => G (b j) (b i)))
    (hp : ∀ u : X, u ≠ 0 → 0 < G u u) :
    ∃ r : ℕ, ∃ g : Fin r → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔ Dependent (drift K b D p) z) ∧
      ∃ f : X → X, AnalyticAt ℝ f 0 ∧ Relative (fun _ => G) f ∧
      (∀ i, drift K b D p i - scalar (residual b f i) ∈
        maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun i => scalar (g i))) ∧
      (∃ V : ι → Fin r → MvPowerSeries ι ℂ, (∀ i k, Approx.Conv (V i k)) ∧
        ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (g k)) ∧
      (∃ L > (0:ℝ), ∀ᶠ x in 𝓝 (0:X),
        ‖fun i => g i (b.equivFunL x)‖ ≤ L * ‖f x‖ ∧
        ‖f x‖ ≤ L * ‖fun i => g i (b.equivFunL x)‖) ∧
      ∃ (U : X → ℝ) (a L C δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ᶠ x in 𝓝 (0:X), |U x| ≤ C * ‖f x‖ ^ (1+δ)) ∧
        (∀ᶠ z : X × X in 𝓝 (0,0),
          a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) := by
  obtain ⟨r,g,ha,hi⟩ := h.generators hr hg
  have he (i : ι) (d : ι →₀ ℕ) : (coeff d (drift K b D p i)).im = 0 := by
    change (coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (force K b D p i))).im = 0
    rw [coeff_map]
    exact Complex.ofReal_im _
  have hint (i : Fin r) := (hi _).mp (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨f,hf,hrel,hm,hv,hb⟩ := (h.pairing ht).exists_replacement b hp he
    h.drift_zero h.drift_flat ha hint (fun z => (hi z).mpr)
  exact ⟨r,g,ha,hi,f,hf,hrel,hm,hv,hb,potential_of_analytic hrel hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Experiment
end
