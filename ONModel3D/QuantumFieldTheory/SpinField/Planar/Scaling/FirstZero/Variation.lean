module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Iteration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial

/-! The test supplies a scale ratio near one before any convergence of
field laws is known. Its limit is positive by the nondegeneracy of a
single subsequential limit tested on the dilated probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {D : Set (Point 2)}
  {A : Source} {s t : ℝ}

theorem ratio_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (r : Spacing) (ht : Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 t)) : 0 < t := by
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  have hv : Vanishing a := tendsto_spacing_zero.comp ha
  obtain ⟨k, μ, hk, hl, hn, _⟩ := probe_extract hν hS hp hv
  have hm := ha.comp hk.tendsto_atTop
  have he := (tendsto_probe_factor hS hl (Dilation.probe r p)).const_mul (r.val ^ 3)
  refine (mul_pos (pow_pos r.property 3)
    (Real.sqrt_pos.mpr (hn.2 0 _ (Dilation.probe_ne_zero r hp)))).trans_eq
      (tendsto_nhds_unique_of_eventuallyEq he (ht.comp hm) ?_)
  filter_upwards [hm.eventually (probe_pos hν hS hp)] with j hj
  simp only [Function.comp_apply] at hj ⊢
  simp only [probeUnit, dite_eq_left hj, Dilation.norm ν hS, div_eq_mul_inv, mul_assoc]
  rw [mul_comm (probeNorm ν S p (a (k j)))⁻¹]

theorem ratio_of_parameter (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Valid A) (r : Spacing) (ht : 0 < t)
    (h : Tendsto (parameter ν S p A) atBot (𝓝 t))
    (hs : Tendsto (parameter ν S p (rescale r A)) atBot (𝓝 s)) :
    ∃ q : ℝ, 0 < q ∧ Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 q) := by
  have hm := h.comp (Dilation.tendsto_mesh r)
  have hb := probe_pos hν hS hp
  suffices hq : Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 (Real.sqrt (s / t))) from
    ⟨_, ratio_pos hν hS hp r hq, hq⟩
  refine (hs.div hm ht.ne').sqrt.congr' ?_
  filter_upwards [parameter_rescale hν hS hp ha r, hm.eventually_ne ht.ne', hb,
    (Dilation.tendsto_mesh r).eventually hb] with a he hn hb₁ hb₂
  simp only [Pi.div_apply, Function.comp_apply] at hn hb₂ ⊢
  rw [he, mul_div_cancel_right₀ _ hn, Real.sqrt_sq (div_pos hb₂ hb₁).le]

theorem variation_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ Δ : ℝ, Regular ν (probeUnit ν S p) Δ ∧ ∀ r : Spacing,
      Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) / probeNorm ν S p a)
        atBot (𝓝 (r.val ^ Δ)) := by
  obtain ⟨B, hb, ⟨t, ht, h⟩, hm⟩ := positive_parameter hν hS hp ho hne ha hl
  obtain ⟨Δ, hr⟩ := Dilation.power (continuous_probeNorm ν hS p)
    (ratio_extend (probe_pos hν hS hp) (hm.mono fun r ⟨_, hs⟩ =>
      ratio_of_parameter hν hS hp hb.valid r ht h hs))
  obtain ⟨hl', hu⟩ :=
    exponent_bounds hν (frequently_lower hν) (probe_comparable hν hS hp) hr
  exact ⟨Δ, Collision.probe_regular hν hS hp hl' hu hr, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
