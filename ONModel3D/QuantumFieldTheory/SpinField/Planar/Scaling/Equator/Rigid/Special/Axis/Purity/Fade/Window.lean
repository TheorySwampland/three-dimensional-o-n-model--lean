module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Reset.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support
import Mathlib.Tactic.FinCases

/-! A reading of a disk is supported, along the mesh, in a plane layer
whose one-site neighborhood fits in a box. Enlarging to the whole layer
keeps all matrix entries nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Thermal.Dose.Transport.Physical.Pinch (Bright)
open Equator.Plane (layer place mem_block block_mono)
open Recovery.Plane.Sheet.Mirror
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {r : ℝ}
  {P : Patch} {X : Ultra.operators Wave.Layer}

private theorem sample_layer {i : ℕ} {x : UniqueCFT.Entropy.Sweep.Site}
    (hr : 0 < r) (hx : samplePoint t i x ∈ Metric.ball 0 r) :
    x ∈ layer ⌊r * Real.exp (t i)⌋₊ := by
  rw [Metric.mem_ball,dist_zero_right,samplePoint,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_comm] at hx
  rw [layer,Fintype.mem_piFinset]
  intro j
  have hk : |(x j : ℝ)| ≤ r * Real.exp (t i) := by
    fin_cases j
    · simpa using (Complex.abs_re_le_norm (UniqueCFT.Entropy.Sweep.embed x)).trans hx.le
    · simpa using (Complex.abs_im_le_norm (UniqueCFT.Entropy.Sweep.embed x)).trans hx.le
  refine Finset.mem_Icc.mpr ?_
  rw [Int.natCast_floor_eq_floor (mul_nonneg hr.le (Real.exp_pos _).le)]
  exact ⟨neg_le.mp (Int.le_floor.mpr (by simpa only [Int.cast_neg] using neg_le.mp (abs_le.mp hk).1)),
    Int.le_floor.mpr (abs_le.mp hk).2⟩

theorem window (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hr : 0 < r)
    (hP : InRect (nested U W) t (Metric.ball 0 r) P) (hX : Bright (nested U W) P X) :
    ∀ᶠ i in U, BrightRow W X i (layer ⌊r * Real.exp (t i)⌋₊) := by
  obtain ⟨u,v,huv,hrect⟩ := hP
  let B (i : ℕ) := layer ⌊r * Real.exp (t i)⌋₊
  let Q : Patch := fun i _ => B i
  have hsub : ∀ᶠ p : Index in nested U W, P.bits p ⊆ Q.bits p :=
    hrect.mono fun _ hp => block_mono le_rfl fun x hx => sample_layer hr (huv (hp x hx))
  have hfit : ∀ᶠ p : Index in nested U W, Q.bits p ⊆ Patch.total p := by
    refine eventually_nested.mpr (.of_forall fun i =>
      Eventually.filter_mono hW (eventually_curry_iff.mpr ?_))
    filter_upwards [Equator.Plane.Limit.eventually_layer (B i)] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  filter_upwards [eventually_nested.mp hX,eventually_nested.mp hsub,eventually_nested.mp hfit]
    with i hi hsi hfi
  unfold BrightRow
  filter_upwards [hi,hsi,hfi] with q hq hsq hfq
  obtain ⟨hs,M,hM,hm⟩ := hq
  obtain ⟨N,hN,hn⟩ := enlarge_nonneg hsq hfq M hm
  exact ⟨hfq,N,hM.trans hN,hn⟩

theorem window_box (r d : ℕ) :
    neighborhood (area (block d (layer r))) ⊆ box (r+1) := by
  intro x hx
  obtain ⟨u,hu,hclose⟩ := Support.neighborhood_near hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have hx' := (mem_block.mp hi).1
  rw [layer,Fintype.mem_piFinset] at hx'
  refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_
  have hc : |x j - place i.1 j| ≤ (1:ℤ) := hclose j
  have hy : |place i.1 j| ≤ (r:ℤ) := by
    fin_cases j
    · simp [place]
    · exact abs_le.mpr (Finset.mem_Icc.mp (hx' 0))
    · exact abs_le.mpr (Finset.mem_Icc.mp (hx' 1))
  have := abs_le.mp hc
  have := abs_le.mp hy
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
