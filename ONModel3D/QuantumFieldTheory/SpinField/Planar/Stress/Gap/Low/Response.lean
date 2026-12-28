module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal

/-!
# The exterior magnetic test sees no invisible source

At physical radius u the support shell fits in a fixed annulus
of ratio six. The window, its weights and its test may all vary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open Report
open Construction.Displacement.Report (Window wall SingleBox)
open scoped Topology

variable {s : ℕ} {u d p a : ℝ} {V : PointSource n}
    {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

theorem exterior_zero {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hf : ∀ x, |x| ≤ 1 → |φ x| ≤ 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : V.Degree p) (hi : V.Invisible ν (magneticTests z))
    (hu : 0 < u) (hC : 0 < C) (hN : noise.toMeasure ≪ volume)
    (hd : 0 < d) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ U : Window ν C m ⌊u * n k⌋₊,
      ∀ w, Report.Test w 1 → |pairing ν (V.X k) (φ ∘ U.value noise w)| ≤ d := by
  let v : ℝ := u / (96 * (1 : ℕ))
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨Z⟩ := exists_screen hν ht hn hp 3 hv
  have hs := simultaneous hφ hf hν hS h hn hi hv hC Z hN hd m
  have hr : ∀ᶠ k in atTop, size v (n k) < ⌊u * n k⌋₊ ∧ ⌊u * n k⌋₊ ≤ 2 * size v (n k) := by
    simpa only [size, v, one_mul] using radii hn (le_refl 1) hu
  filter_upwards [hs, hr, (size_grows hn hv).eventually (eventually_gt_atTop 0)] with
    k hk hkr hpos U w hw
  obtain ⟨b, hb, he⟩ := window_lift hν hpos hkr.1 hkr.2 hC.le U
  rw [Window.value, he]
  exact hk b hb w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
