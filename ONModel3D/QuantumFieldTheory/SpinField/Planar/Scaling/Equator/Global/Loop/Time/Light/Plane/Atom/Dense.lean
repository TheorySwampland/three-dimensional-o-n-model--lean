module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! # Finite digit cylinders span the whole plane Hilbert space -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open MeasureTheory MeasurableSpace Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit word)
open Equator.Plane.Bridge (Row hit hit_iff)
open scoped InnerProductSpace

private def hitSets : Set (Set (SpinConfiguration 2)) :=
  {A | ∃ (s : Finset Bit) (x : Row s), hit x = A}

private theorem face_generated : Recovery.Plane.face = generateFrom hitSets := by
  classical
  let digitCylinders : Set (Set (Bit → Bool)) := {A | ∃ (s : Finset Bit) (x : Row s), cylinder x = A}
  have hp : (inferInstance : MeasurableSpace (Bit → Bool)) = generateFrom digitCylinders := by
    apply le_antisymm
    · change MeasurableSpace.pi ≤ generateFrom digitCylinders
      rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply generateFrom_le
      rintro _ ⟨i,B,_,rfl⟩
      change MeasurableSet[generateFrom digitCylinders] ((fun ω : Bit → Bool => ω i) ⁻¹' B)
      let fiber (b : B) : Row ({i} : Finset Bit) := fun _ => b.val
      have he : (fun ω : Bit → Bool => ω i) ⁻¹' B = ⋃ b : B, cylinder (fiber b) := by
        ext ω
        rw [mem_iUnion]
        constructor
        · intro hω
          refine ⟨⟨ω i,hω⟩,?_⟩
          change readPattern {i} ω = _
          funext j
          change ω j = ω i
          rw [Finset.mem_singleton.mp j.property]
        · rintro ⟨b,hb⟩
          have hb' := congrFun (show readPattern {i} ω = fiber b from hb)
            (⟨i,Finset.mem_singleton_self i⟩ : ↥({i} : Finset Bit))
          change ω i = b.val at hb'
          change ω i ∈ B
          rw [hb']
          exact b.property
      rw [he]
      exact MeasurableSet.iUnion fun b => measurableSet_generateFrom ⟨{i},fiber b,rfl⟩
    · exact generateFrom_le (by rintro _ ⟨s,x,rfl⟩; exact measurableSet_cylinder x)
  change CenterPlane.observed 2 (Stiffness.Markov.level 0 0) = generateFrom hitSets
  rw [← Equator.Plane.Bridge.exact_layer,hp,comap_generateFrom]
  congr 1
  ext A
  constructor
  · rintro ⟨B,⟨s,x,rfl⟩,rfl⟩
    exact ⟨s,x,rfl⟩
  · rintro ⟨s,x,rfl⟩
    exact ⟨cylinder x,⟨s,x,rfl⟩,rfl⟩

private theorem hit_pi : IsPiSystem hitSets := by
  classical
  rintro _ ⟨s,x,rfl⟩ _ ⟨t,y,rfl⟩ ⟨σ,hs,ht⟩
  refine ⟨s ∪ t,readPattern (s ∪ t) (word σ),?_⟩
  ext τ
  simp only [mem_inter_iff,hit_iff]
  constructor
  · intro h
    exact ⟨fun j => (h ⟨j,Finset.mem_union_left t j.property⟩).trans (hit_iff.mp hs j),
      fun j => (h ⟨j,Finset.mem_union_right s j.property⟩).trans (hit_iff.mp ht j)⟩
  · rintro ⟨hx,hy⟩ j
    rcases Finset.mem_union.mp j.property with hj | hj
    · exact (hx ⟨j,hj⟩).trans (hit_iff.mp hs ⟨j,hj⟩).symm
    · exact (hy ⟨j,hj⟩).trans (hit_iff.mp ht ⟨j,hj⟩).symm

theorem atom_dense (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    (Submodule.span ℂ {v | ∃ (s : Finset Bit) (x : Row s), atom ν x = v}).topologicalClosure = ⊤ := by
  let seeds : Set (Whole ν) := {v | ∃ (s : Finset Bit) (x : Row s), atom ν x = v}
  let K := (Submodule.span ℂ seeds).topologicalClosure
  change K = ⊤
  let : CompleteSpace K := by dsimp only [K]; infer_instance
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hint : Integrable (⇑v.val) ν.toMeasure := (Lp.memLp v.val).integrable one_le_two
  have htest {s : Finset Bit} (x : Row s) : ∫ σ in hit x, v.val σ ∂ν.toMeasure = 0 := by
    have ha : atom ν x ∈ K := (Submodule.span ℂ seeds).le_topologicalClosure
      (Submodule.subset_span ⟨s,x,rfl⟩)
    have h := (K.mem_orthogonal v).mp hv _ ha
    change inner ℂ (atom ν x).val v.val = 0 at h
    simpa only [atom,L2.inner_indicatorConstLp_one] using h
  have hun : ∫ σ, v.val σ ∂ν.toMeasure = 0 := by
    simpa only [hit,UniqueCFT.Entropy.cylinder_empty,preimage_univ,setIntegral_univ] using
      htest (fun _ : ↥(∅ : Finset Bit) => false)
  have hzero (A : Set (SpinConfiguration 2)) (hA : MeasurableSet[Recovery.Plane.face] A) :
      ∫ σ in A, v.val σ ∂ν.toMeasure = 0 := by
    refine @induction_on_inter (SpinConfiguration 2) Recovery.Plane.face
      (fun S _ => ∫ σ in S, v.val σ ∂ν.toMeasure = 0) hitSets face_generated hit_pi ?_ ?_ ?_ ?_ A hA
    · exact setIntegral_empty
    · rintro _ ⟨s,x,rfl⟩
      exact htest x
    · intro S hS h
      simpa only [h,zero_add,hun] using integral_add_compl (Recovery.Plane.face_le _ hS) hint
    · intro f hd hf h
      rw [integral_iUnion (fun i => Recovery.Plane.face_le _ (hf i)) hd hint.integrableOn]
      simp [h]
  apply Subtype.ext
  change v.val = (0 : Lp ℂ 2 ν.toMeasure)
  apply Lp.ext
  exact (lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero Recovery.Plane.face_le v
    (by norm_num) (by norm_num) (fun _ _ _ => hint.integrableOn) (fun A hA _ => hzero A hA)).trans
    (Lp.coeFn_zero ℂ 2 ν.toMeasure).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
