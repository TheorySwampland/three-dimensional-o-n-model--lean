module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Gain.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Passage to the full state at a fixed bond plane

The boxes increase in the two transverse directions and below the
plane. Adjoining the reflected copies gives an exhaustion of the lattice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

open Critical
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ProbabilityTheory
open Shell (mirror mirror_nonneg)
open Mesh.Grid (centered)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r h s : ℕ}
  {X : Observable} {σ C K M : ℝ}

theorem tendsto_law (hν : Row β ν) (h : ℕ) :
    Tendsto (fun n => (Half.law (band h n) β)) atTop (𝓝 ν) := by
  rw [hν.state]
  have ht := XY.tendsto_freeLaw (coupling_pos β).le (exhaust h)
  simp only [XY.freeLaw, ContactGrid.aligned_exterior] at ht
  exact ht

theorem tendsto_reading (hν : Row β ν) (h : ℕ) (hX : Continuous X) :
    Tendsto (fun n => ∫ ω, X ω ∂(Half.law (band h n) β).toMeasure) atTop (𝓝 (∫ ω,
        X ω ∂ν.toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨X, hX⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp (tendsto_law hν h)

theorem covariance_bound (hν : Row β ν)
    (hp : Thin.PowerOne σ C K) (hq : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C) (hr : 1 ≤ r) (hs : r < h) (hk : K*r ≤ h)
    (hy : max C 1 * ((r:ℝ)/h)^σ ≤ 1/4)
    (hX : Continuous X) (hf : DependsOn X (box r : Set Site))
    (hi : Signed X) (hm : ∀ ω, |X ω| ≤ M) :
    (∫ ω, X ω * (band h 0).turn X ω ∂ν.toMeasure) - (∫ ω, X ω ∂ν.toMeasure)^2 ≤
      (20 * (max C 1 * ((r:ℝ)/h)^σ)^2 * M)^2 := by
  have ht := tendsto_reading hν h (hX.mul ((band h 0).continuous_turn hX))
  apply le_of_tendsto (ht.sub ((tendsto_reading hν h hX).pow 2))
  filter_upwards [eventually_subset_box (box r)] with n hn
  have hb : box r ⊆ (band h n).left := by
    intro x hx
    have h₁ := (coord_le hx 2).2
    exact Finset.mem_filter.mpr ⟨hn hx, by omega⟩
  exact (Half.finite_bound (band h n)) hp hq hσ hC hb hr hs hk hy hX hf hi hm

theorem bond_covariance (hν : Row β ν) (hX : InBox ν r X) (h : ℕ) :
    axis.reflectedCov ν.toMeasure (2 * (h:ℤ) + 1) X =
      (∫ ω, X ω * (band h 0).turn X ω ∂ν.toMeasure) - (∫ ω, X ω ∂ν.toMeasure)^2 := by
  have hθ := axis.mirror_preserving hν.reflected (2 * h + 1)
  have hi : MemLp (axis.reflect (2 * h + 1) X) 2 ν.toMeasure :=
    hX.memLp.comp_measurePreserving hθ
  have he : (∫ ω, axis.reflect (2 * h + 1) X ω ∂ν.toMeasure) = ∫ ω, X ω ∂ν.toMeasure :=
    Transfer.invariant hθ hX.measurable
  rw [Normal.reflectedCov, covariance_eq_sub hX.memLp hi, he, sq]
  have hf : axis.reflect (2 * h + 1) X = (band h 0).turn X := by
    funext ω
    change X (ω ∘ (Normal.axis 2).mirror (2*h+1)) = _
    rw [Normal.axis_mirror]
    rfl
  rw [hf]
  rfl

theorem mirror_continuous (hν : Row β ν)
    (hp : Thin.PowerOne σ C K) (hq : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C) (hr : 1 ≤ r) (hh : r < h) (hs : h < s) (hk : K*r ≤ h)
    (hy : max C 1 * ((r:ℝ)/h)^σ ≤ 1/4)
    (hX : Continuous X) (hf : DependsOn X (box r : Set Site))
    (hi : Signed X) (hm : ∀ ω, |X ω| ≤ M) :
    mirror ν (centered ν X) s ≤ 20 * (max C 1 * ((r:ℝ)/h)^σ)^2 * M := by
  have hM := (abs_nonneg _).trans (hm (exterior 0))
  have hb := inBox_bounded ν (.of_continuous hX) hf
  have hrs : r ≤ s := by omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [centered_square hν hb hrs, square hν hb hrs, add_sub_cancel_right]
  refine (axis.reflectedCov_antitone hν.reflected (InBox.slab hb)
    (k := 2*h+1) (by omega) (by omega)).trans ?_
  rw [bond_covariance hν hb h]
  exact covariance_bound hν hp hq hσ hC hr hh hk hy hX hf hi hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
