module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Classify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Classify
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Exponent

/-! Classification in the actual cell-dependent axial unit. No
continuity in the lattice spacing of this unit is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.WightmanAxiom
open FirstZero.Ball (unit_test exponent_eq)
open Reflect (index)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (h : Comparison ν) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include h hg hν hS hp hQ

theorem Comparison.classifies (hr : Reconstructs (normalizedLaw Q) M W) :
    ClassifiesScalingLimits ν S (axialUnit hν) (normalizedLaw Q) W (index Q) := by
  have ht := h.tests hg hν hS hp
  have hu := ht.subsingleton hg hν hS hp
  obtain ⟨hn, hv⟩ := cluster_unit hν hS hp hQ
  constructor
  · intro a w ρ ha hw hρ
    have hl := (ht.field hg hν hS hp hQ).1.comp (Ratio.tendsto_atBot_of_vanishing ha)
    obtain ⟨_, hf⟩ := unit_test (nondegenerate_map_smul hn (normalizer Q (hg.unit hν hS hp hQ)).property)
    let z := axialUnit hν
    obtain ⟨c, hc, he⟩ := ratio_limit (r := fun j => (w (a j)).val / (z (a j)).val)
      hw hl hρ hf (Eventually.of_forall fun j =>
        ⟨div_pos (w (a j)).property (z (a j)).property, by
          simpa only [z, changedLaw, law, Function.comp_apply, smul_smul,
            div_mul_cancel₀ _ (axialUnit hν (a j)).property.ne'] using law_change ν hS z w (a j)⟩)
    refine ⟨c, hc, he, ?_⟩
    rw [(he c).mpr rfl]
    have hs := reconstructs_smul hr c
    refine ⟨⟨_, _, hs⟩, fun T V hV => ?_⟩
    rw [reconstructs_unique hV hs]
    exact fun _ _ _ => rfl
  · intro w a ρ ha hw hρ
    have hl := full_of_subsingleton hν hS hp hu hQ
    have hb := probe_pos hν hS hp
    obtain ⟨c, hc, he⟩ := ratio_on_mesh hS hb ha hw hρ
      (hl.1.comp (Ratio.tendsto_atBot_of_vanishing ha)) hv
    rw [(he c).mpr rfl]
    exact competing_moments hS hb hl ha hc
  · intro ρ hρ d
    obtain ⟨P, hP, c, rfl⟩ := competing_cluster hν hS hp hρ
    obtain rfl := hu hP hQ
    have hs := Collision.scales_adjust (h.primary hg hν hS hp hP).1 c
    exact ⟨fun hd => exponent_eq (nondegenerate_map_smul hn c.property) hd hs,
      fun e => e.symm ▸ hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
