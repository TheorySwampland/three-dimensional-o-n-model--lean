module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Unique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full

/-! From one sparse comparison to the joint conformal limit and
classification. The sole additional estimate on the free state is
the nested one-sided inequality of positive lattice correlations.
In particular no growth assumption or a priori exponent occurs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.WightmanAxiom
open ConformalFieldTheory (criterion Patch)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (h : Comparison ν) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include h hν hS hp

theorem Comparison.measured : Measured ν S p :=
  (measured_iff hν hS hp).mpr fun _ hQ => ⟨_, Visible.primary hν hS hp h hQ⟩

theorem Comparison.unique : (clusterLaws ν S p).Subsingleton :=
  Visible.unique hν hS hp h

theorem Comparison.field (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) := by
  have hl := full_of_subsingleton hν hS hp (h.unique hν hS hp) hQ
  have hu := Visible.unit hν hS hp h hQ
  have hx (a : ℕ → Spacing) (ha : Tendsto a atTop atBot) :
      HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q) :=
    axialUnit_limit hν hS hp (tendsto_spacing_zero.comp ha) (hl.1.comp ha) hu
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  refine ⟨tendsto_of_seq_tendsto fun b hb => (hx b hb).1, fun n f =>
    ⟨((hx a ha).2 n f).1, fun c => integrable_law ν hS _ c n f, ?_⟩⟩
  exact tendsto_of_seq_tendsto fun b hb => ((hx b hb).2 n f).2.2

omit hp in
theorem Comparison.resolve :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (d : ℝ),
      IsConformalScalingLimit ν S z μ M W K d ∧ ClassifiesScalingLimits ν S z μ W d := by
  obtain ⟨Q, hQ⟩ := cluster_nonempty hν hS plateau_ne_zero
  obtain ⟨hs, hc⟩ := Visible.primary hν hS plateau_ne_zero h hQ
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS plateau_ne_zero hQ
  exact (criterion hν hS plateau plateau_ne_zero).mpr
    ⟨⟨Q, (h.unique hν hS plateau_ne_zero).eq_singleton_of_mem hQ⟩,
      Q, _, cluster_competes hν hS plateau_ne_zero hQ, hs, Patch.of_conformal hr.1 hk hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
