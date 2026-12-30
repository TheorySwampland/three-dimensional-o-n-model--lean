module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import Mathlib.Tactic.Positivity

/-! A common bounded thermal window gives the desired accuracy
for every matrix supported on the aligned unit disc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply
open Equator.Loop.Time
open Light (Index)
open Light.Ultra (operator operators vector act)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Margin (finite)
open Equator.Plane (block_mono block_sdiff data)

set_option maxHeartbeats 1000000 in
theorem entry (β : ℕ → Band)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (β i)) atTop (𝓝 0))
    (b : ℕ → Reading) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Set ℂ) (c : ℕ → Reading), Bornology.IsBounded D ∧
      (∀ᶠ i in U, ∀ j ∈ (c i).s, planePosition (a i) j.1 ∈ D) ∧
      ∀ X : operators Light.Wave.Layer,
        Light.Wave.On V (Rows.patch (sites t alignedPose (Metric.ball (0 : ℂ) 1))) X →
        ∀ C : ℝ, (∀ p, ‖X.val p‖ ≤ C) →
        ‖inner ℂ (operator V X (vector V (state β))) (vector V (waveSeq β b)) -
          inner ℂ (operator V X (vector V (state β))) (vector V (waveSeq β c))‖ ≤
            (4*C + 2*C^2 + 1)*δ := by
  obtain ⟨M,D,hD,hwindow⟩ := window β ht he hmass (show 0 < (δ^2/2)^2 by positivity)
  choose c hc hc' using fun i => restrict_reading (β i) (b i) (M i) (sq_pos_of_pos hδ)
  refine ⟨D,c,hD,(hwindow.filter_mono hu).mono fun i hi j hj => hi.2.1 _ (hc i j hj),?_⟩
  intro X hX C hC
  let P := Rows.patch (sites t alignedPose (Metric.ball (0 : ℂ) 1))
  have aux : ∀ᶠ p : Index in V, ∀ hs : P.bits p ⊆ Light.Patch.total p,
      ∀ T : Rows.Mat (P.bits p), ‖Light.Wave.onRegion hs T‖ ≤ C →
      ‖inner ℂ (Light.Wave.onRegion hs T ((state β).val p)) (waveVector (β p.1) (b p.1) p) -
        inner ℂ (Light.Wave.onRegion hs T ((state β).val p)) (waveVector (β p.1) (c p.1) p)‖ ≤
          (4*C + 2*C^2 + 1)*δ := by
    apply Filter.Eventually.filter_mono hv
    apply Light.eventually_mesh.mpr
    filter_upwards [hwindow.filter_mono hu] with i hi
    obtain ⟨hi,_,hd⟩ := hi
    filter_upwards [hd,hc' i] with n h₁ h₂
    obtain ⟨hsub,hI⟩ := h₁
    obtain ⟨_,hr⟩ := h₂
    filter_upwards [hI,hr] with k hk hr hs T hT
    rw [block_sdiff,block_sdiff] at hk
    have hbound := finite (C := C) (data (sample (β i) n))
      (block_mono (le_refl k) hi) (block_mono (le_refl k) hsub)
      hδ hk T hT ((b i).wave (0,n,k)) ((c i).wave (0,n,k))
      ((b i).abs_wave_le_one (0,n,k)) ((c i).abs_wave_le_one (0,n,k)) hr
    exact hbound
  rw [Light.Ultra.operator_vector]
  have hlim := ((Light.Ultra.inner_vector V (act X (state β)) (waveSeq β b)).sub
    (Light.Ultra.inner_vector V (act X (state β)) (waveSeq β c))).norm
  apply le_of_tendsto hlim
  filter_upwards [hX,aux] with p hp h
  obtain ⟨hs,T,hT⟩ := hp
  have hn := hC p
  rw [hT] at hn
  change ‖inner ℂ (X.val p ((state β).val p)) (waveVector (β p.1) (b p.1) p) -
    inner ℂ (X.val p ((state β).val p)) (waveVector (β p.1) (c p.1) p)‖ ≤ _
  rw [hT]
  exact h hs T hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin
end
