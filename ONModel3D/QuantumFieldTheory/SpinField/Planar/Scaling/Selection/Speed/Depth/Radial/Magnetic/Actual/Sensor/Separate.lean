module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Tangent.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Physical

/-! The actual normalized detector separates the constant solutions
of the wall recursion. The low potential identifies the direction,
and the stationary response returns that direction without any
additional choice of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Critical Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert project)
open Letter.Packet.Field
open Annulus.Symmetry (fixedEigen fixedEigen_finite)
open Letter.Period (StationaryCoordinates)
open Recovery.Letter (Word)
open Predict (reading)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r N : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r) (z : Fin r → ℝ)

theorem potential_ne (hz : z ≠ 0) : (s.potential z).val ≠ 0 := by
  intro h
  have he : s.potential z = 0 := Subtype.ext h
  exact hz (funext fun i => (s.read_top z i).symm.trans (by rw [he,map_zero]; rfl))

variable {s z} {I : Type} [Fintype I]
    {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {hN : a.detector.sites ⊆ box N}

theorem Absolute.signal (h : Absolute v.fixed v.homogeneous a.detector hN L)
    {x : I → ℝ} (hz : z ≠ 0) (he : ∑' k, L k x = (s.potential z).val) :
    law (panel v.fixed v.homogeneous a.detector hN L) x = ⟨s.state z,s.state_mode z⟩ := by
  have := fixedEigen_finite v.system v.orthogonal 3
  have hs : Summable fun k => L k x := by
    by_contra hn
    exact potential_ne s z hz (he.symm.trans (tsum_eq_zero_of_not_summable hn))
  have hj (j) : ∑' k, panel v.fixed v.homogeneous a.detector hN L j k x =
      ∑ w : Word A N, reading v.fixed v.homogeneous (point w) j (s.potential z).val •
        a.detector.test (project hN w) := by
    rw [h.panel_sum j x hs,he]
    exact probe_sum _ _ _ _ _ _ fun w => (Tangent.spatial s z w j).summable
  have ht := hasSum_sum (s := (univ : Finset (Word A N))) fun w _ =>
    (Tangent.time s z w).smul_const (a.detector.test (project hN w))
  rw [law]
  simp_rw [hj]
  rw [ht.tsum_eq]
  apply s.orthonormalBasis.toBasis.repr.injective
  ext i
  exact (Tangent.detected a (Letter.Center.Test.marginal v.estimates s.dynamics.Q) hN z i).trans
    (s.orthonormalBasis_state z i).symm

theorem Absolute.separates (h : Absolute v.fixed v.homogeneous a.detector hN L)
    {M : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    (hM : ∀ x : I → ℝ, x ≠ 0 → x = ∑' k, M k x →
      ∃ z : Fin r → ℝ, z ≠ 0 ∧ ∑' k, L k x = (s.potential z).val) :
    Separates M (panel v.fixed v.homogeneous a.detector hN L) := by
  intro x hx hfix
  obtain ⟨z,hz,he⟩ := hM x hx hfix
  rw [h.signal a hz he]
  exact fun h₀ => hz (s.state_zero z (congrArg Subtype.val h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
