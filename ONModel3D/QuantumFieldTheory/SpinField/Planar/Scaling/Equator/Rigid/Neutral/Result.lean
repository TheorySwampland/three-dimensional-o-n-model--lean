module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Inversion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Criterion

/-! A criterion using exclusively products of unscaled positive XY
moments. Neither a probe nor a field normalization nor a candidate
exponent is part of the lattice comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.WightmanAxiom
open ConformalFieldTheory (criterion Patch)
open Reflect (Along sites sites_lattice)

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (h : Test ν) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include h hν hS hp

theorem Test.primary :
    ∃ d : ℝ, d < 3/2 ∧ ∀ Q ∈ clusterLaws ν S p,
      0 < line Q 1 ∧ Scales Q d ∧ Conformal (Magnetic.kernel Q) d := by
  obtain ⟨d, hd, hw⟩ := (h.shape hν hS hp).scales hν hS hp
  refine ⟨d, hd, fun Q hQ => ?_⟩
  obtain ⟨hu, hs⟩ := hw Q hQ
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  obtain ⟨u, _, ht⟩ := Visible.samples hν hS hp hu hQ
  have hb : Along (sites ν) (fun _ => d) u (normalizedKernel Q) d := ⟨tendsto_const_nhds, ht.2⟩
  refine ⟨hu, hs, ConformalFieldTheory.Ward.of_tested hr hk ha hs
    (cluster_orthogonal hν hS hQ) ?_⟩
  intro n _ he l
  have hi := h.inverts hν hS hp hQ hu hs he
  exact ((hi.local hν (sites_lattice ν) hb l).unscale hu).tested hν hS hp hQ

theorem Test.measured : Measured ν S p := by
  obtain ⟨d, _, hd⟩ := h.primary hν hS hp
  exact (measured_iff hν hS hp).mpr fun Q hQ => ⟨d, (hd Q hQ).2⟩

omit hp in
theorem Test.resolve :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (d : ℝ),
      IsConformalScalingLimit ν S z μ M W K d ∧ ClassifiesScalingLimits ν S z μ W d := by
  obtain ⟨Q, hQ⟩ := cluster_nonempty hν hS plateau_ne_zero
  obtain ⟨d, _, hd⟩ := h.primary hν hS plateau_ne_zero
  obtain ⟨_, hs, hc⟩ := hd Q hQ
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS plateau_ne_zero hQ
  have hu := (h.shape hν hS plateau_ne_zero).unique hν hS plateau_ne_zero
  exact (criterion hν hS plateau plateau_ne_zero).mpr
    ⟨⟨Q, hu.eq_singleton_of_mem hQ⟩,
      Q, d, cluster_competes hν hS plateau_ne_zero hQ, hs, Patch.of_conformal hr.1 hk hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
