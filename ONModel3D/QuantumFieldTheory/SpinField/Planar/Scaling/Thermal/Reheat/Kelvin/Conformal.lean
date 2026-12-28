module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Patch

/-! A variable-temperature realization satisfying the sparse
ratio experiment has both a definite magnetic dimension and full
conformal covariance. The exponent is read from its own profile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open Reheat.Reconstruction (inverted)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {m : ℕ}
    {X : Config 2 (m+m)} {V : Set (Point 2)}

theorem Inverts.test (h : Inverts P m) (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hi : Function.Injective X) (hx : Away X) :
    Test S P X := by
  intro ε hε
  obtain ⟨b,a,z,ha⟩ := hP
  refine ⟨b,a,z,ha,Eventually.frequently ?_⟩
  have ht := (ratio_limit ha hS hp hi).sub (ratio_limit ha hS hp (inverted hi))
  rw [h X hi hx,sub_self] at ht
  exact (ht.eventually_le_const hε).mono fun _ he => sub_le_iff_le_add'.mp he

theorem Experiment.sparse (h : Experiment S P) (hS : IsRawField S) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), 0 < profile P r) (hz : 0 ∉ V) : Reconstruction.Sparse S P V := by
  intro k
  obtain ⟨_,_,hs⟩ := h (max k 2) (le_max_right _ _)
  obtain ⟨_,_,_,m,hm,ht,_⟩ := hs.exists
  refine ⟨m,(le_max_left _ _).trans hm,fun X hi hx => ?_⟩
  exact (ht.inverts hS hP hp).test hS hP hp hi (fun i he => hz (he ▸ hx i))

theorem Experiment.conformal (h : Experiment S P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) :
    Scales P (axisDimension P) ∧ 1/2 < axisDimension P ∧ axisDimension P < 3/4 ∧
    Conformal (componentKernel P) (axisDimension P) := by
  have ho := hg.orbit hη hc hC hS hP
  have hs := h.scales hS hg hη hc hC hP
  have hY : P ∈ Infrared.cluster P (profile P) := by
    refine ⟨fun i : ℕ => Real.exp i,Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop,
      tendsto_const_nhds.congr fun i => ?_⟩
    exact (h.fixed hS hg hη hc hC hP i).symm
  obtain ⟨_,_,hl⟩ := ho.realize hY
  obtain ⟨hlo,hhi⟩ := ho.dimension hl hs
  let V : Set (Point 2) := {0}ᶜ
  have hopen : IsOpen V := isClosed_singleton.isOpen_compl
  have hn : V.Nonempty := ⟨axisPoint 1,axis_ne one_pos⟩
  have hz : 0 ∉ V := fun h => h rfl
  have ht := h.sparse hS hP ho.strict.positive hz
  obtain ⟨_,_,_,ha⟩ := hP
  exact ⟨hs,hlo,hhi,ha.conformal_of_sparse_patch hS hs (by linarith only [hlo]) hopen hn hz ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
