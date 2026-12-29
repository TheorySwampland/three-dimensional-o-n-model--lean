module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Chart

/-! The power on one magnetic orbit at a support point. All physical
readings refer to the same translated family and its actual axial spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open MeasureTheory Filter Set Critical Collision NonGaussian
open Poisson (transform target)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : ℝ → (ℝ → ℝ) → E} {N : ℝ → Network E}
    {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q b C : ℝ}
    {σ : Measure ℝ}

theorem network_maximum (hq : 0 < q) (hb : 0 < b)
    (h : σ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hm : ∀ s, target q b σ s ≤ target q b σ 0)
    (hY : ∀ a, ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ⟪Y a f,Y a g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂σ)
    (hA : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ Ioo (-a) d → Y a f ∈ Strip.diamond N a d)
    (hu : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, g (-x) = g x) →
      ∀ᶠ L : ℝ in atTop, ∀ᶠ a : ℝ in atTop, Chart (N a) ∧
        Strip.Approximants (N a) (Y a g) (a+L) (∫ x, x * ‖transform g x‖ ^ 2 ∂σ)) :
    ∀ v, target q b σ v = target q b σ 0 := by
  refine axial_maximum hq hb h hm hY hA ?_
  intro g hg hc he
  filter_upwards [hu g hg hc he] with L hL
  exact chart hL

theorem magnetic_power (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hY : ∀ a, ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ⟪Y a f,Y a g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂axialSpectrum Q)
    (hA : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ Ioo (-a) d → Y a f ∈ Strip.diamond N a d)
    (hu : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, g (-x) = g x) →
      ∀ᶠ L : ℝ in atTop, ∀ᶠ a : ℝ in atTop, Chart (N a) ∧
        Strip.Approximants (N a) (Y a g) (a+L) (∫ x, x * ‖transform g x‖ ^ 2 ∂axialSpectrum Q)) :
    ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) :=
  line_power hν hS hp hQ (network_maximum hq (half_pos one_pos)
    (capped hν hS hp hQ hy hm) (target_major hν hS hp hQ hm) hY hA hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
