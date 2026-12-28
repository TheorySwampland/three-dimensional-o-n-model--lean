module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Deficit

/-! A criterion entirely in terms of the critical state. Its inputs
are the axial correlations at two integer lengths and the spin words
at the corners of the original and inverted configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η Δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}

/-- Both the exponent and the field unit are read directly on the axis. -/
def AxisTest (ν : State) : Prop := Matches (sites ν) (axisIndex ν)

theorem Local.unscale (h : Local Δ (normalizedKernel Q n l)) (hu : 0 < line Q 1) :
    Local Δ (Magnetic.kernel Q n l) := by
  obtain ⟨x, hx, hz, he⟩ := h
  refine ⟨x, hx, hz, ?_⟩
  filter_upwards [he] with y hy
  unfold normalizedKernel at hy
  rw [mul_left_comm (FirstZero.Ball.weight Δ y)] at hy
  exact mul_left_cancel₀ (pow_ne_zero n (inv_pos.mpr (Real.sqrt_pos.mpr hu)).ne') hy

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

include hg in
theorem AxisTest.primary (h : AxisTest ν) (hQ : Q ∈ clusterLaws ν S p) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  have ha := sites_along hg hν hS hp hu hl
  apply hg.primary_of_tested hν hS hp hQ
  intro n hn he l
  exact ((Matches.patch h hu ha hn he l).unscale (hg.unit hν hS hp hQ)).tested hν hS hp hQ

include hg in
theorem axis_iff : AxisTest ν ↔ Measured ν S p := by
  rw [measured_iff hν hS hp]
  refine ⟨fun h Q hQ => ⟨_, h.primary hg hν hS hp hQ⟩, fun h => ?_⟩
  apply matches_of_limits
  intro u hu
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  obtain ⟨Δ, hs, hc⟩ := h Q hQ
  refine ⟨k, _, _, sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1, ?_⟩
  rw [index_eq hg hν hS hp hQ hs]
  exact normalized_conformal hc

theorem AxisTest.orders (h : AxisTest ν) (ht : Current.BoundedTwist)
    (hQ : Q ∈ clusterLaws ν S p) :
    1/2 < index Q ∧ index Q < 3/4 ∧
      Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) (index Q) := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν ht
  obtain ⟨hs, hc⟩ := h.primary hg hν hS hp hQ
  have hf : Q ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p) :=
    ⟨hQ, (Orbit.fixed_iff_scales hν hS hp hQ).mpr ⟨_, hs⟩⟩
  have he := hg.fixed hν hS hp hf
  rw [Law.dimension_eq hν hS hp hQ hs] at he
  exact ⟨he.1, he.2.1, hg.allOrders hν hS hp hQ hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
