module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Stationary

/-! The two contacts are compared at a common radius with the
corresponding contacts of the unit pair. No contact coefficient
is assumed to have a limit. The far-field bound is used only for
the dilation current, which needs just three powers of decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

def sameGerm (Q : FieldLaw 2) (F : Entries) (r : ℝ) (p q : Point 2) : Prop :=
  Small (fun s => weighted (line Q 1) (line Q r)
    (blowUp (pairTensor F r) p s) (blowUp (pairTensor F 1) q s)) (𝓝[>] 0)

structure PairWard (Q : FieldLaw 2) (F : Entries) : Prop where
  regular : ∀ r > (0:ℝ), PairLaw F r
  far : ∀ r > (0:ℝ), Small (blowUp (pairTensor F r) 0) atTop
  first : ∀ r > (0:ℝ), sameGerm Q F r 0 0
  second : ∀ r > (0:ℝ), sameGerm Q F r (axisPoint r) (axisPoint 1)
  translation : ∀ r > (0:ℝ), ∃ b : ℝ,
    HasDerivAt (fun t => line Q (r * Real.exp t)) b 0 ∧
    Tendsto (shiftWork F r) (𝓝[>] 0) (𝓝 b)

variable {S : LatticeFamily} {Q : FieldLaw 2} {F : Entries} {η c C r : ℝ}
    (d : PairWard Q F)

include d

private theorem compare_contacts {p q : Point 2} (hr : 0 < r)
    (hp : p = 0 ∨ p = axisPoint r) (hq : q = 0 ∨ q = axisPoint 1)
    (h : sameGerm Q F r p q) :
    Tendsto (fun s => line Q 1 * centered (pairTensor F r) p s -
      line Q r * centered (pairTensor F 1) q s) (𝓝[>] 0) (𝓝 0) := by
  refine (Small.limit h).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr),Ioo_mem_nhdsGT
    (half_pos (one_pos : (0:ℝ) < 1))] with s hs hs'
  have ht : 2*s < r := by linarith only [hs.2]
  have ht' : 2*s < 1 := by linarith only [hs'.2]
  rw [shell_weighted _ _ ((d.regular r hr).shell_integrable hr p hp s hs.1 ht)
    ((d.regular 1 one_pos).shell_integrable one_pos q hq s hs.1 ht'),
    centered,centered,work_shell _ _ hs.1,work_shell _ _ hs.1]

private theorem cancel (hr : 0 < r)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), centered (pairTensor F r) 0 s +
      centered (pairTensor F r) (axisPoint r) s + shiftWork F r s = 0 := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with s hs
  have he {R : ℝ} (hR : r < R) := (d.regular r hr).balance hr hz hs.1 (by linarith only [hs.2]) hR
  refine tendsto_nhds_unique (f := fun _ : ℝ => centered (pairTensor F r) 0 s +
    centered (pairTensor F r) (axisPoint r) s + shiftWork F r s)
    tendsto_const_nhds ((d.far r hr).limit.congr' ?_)
  filter_upwards [eventually_gt_atTop r] with R hR
  rw [← he hR,centered,work_shell _ _ (hr.trans hR)]

theorem PairWard.power (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    1/2 < axisDimension Q ∧ axisDimension Q < 3/4 ∧
      ∀ r > (0:ℝ), profile Q r = r ^ (-2*axisDimension Q) := by
  let b (r : ℝ) := deriv (fun t => line Q (r * Real.exp t)) 0
  have h (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t => line Q (r * Real.exp t)) (b r) 0 ∧
      Tendsto (shiftWork F r) (𝓝[>] 0) (𝓝 (b r)) := by
    obtain ⟨a,hd,hl⟩ := d.translation r hr
    rw [show b r = a from hd.deriv]
    exact ⟨hd,hl⟩
  refine log_scaling (b := b) hS hg hη hc hC hQ (fun r hr => (h r hr).1) ?_
  intro r hr
  have h₀ := compare_contacts d hr (.inl rfl) (.inl rfl) (d.first r hr)
  have h₁ := compare_contacts d hr (.inr rfl) (.inr rfl) (d.second r hr)
  have h₂ := ((h r hr).2.const_mul (line Q 1)).sub ((h 1 one_pos).2.const_mul (line Q r))
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique h₂ ?_
  have hl := (h₀.add h₁).neg
  rw [zero_add,neg_zero] at hl
  refine hl.congr' ?_
  filter_upwards [cancel d hr hz,cancel d one_pos hz] with s hsr hs₁
  rw [eq_neg_of_add_eq_zero_right hsr,eq_neg_of_add_eq_zero_right hs₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
