module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Gaussian
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Reduction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read

/-! Failure of strict negativity in one quartet forces the
box-normalized realization to be Gaussian. At pure contact two
disjoint windows give such a test directly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Magnetic (kernel)
open FirstZero.Ball (RealWord reading integrate eventually_separate)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem strict_of_marginal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hng : HasNonGaussianMarginal Q) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
      fourthCumulant Q e g < 0 := by
  have hv := (cluster_unit hν hS hf hQ).2
  obtain ⟨a,ha,hl⟩ := hQ
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k,ρ,M,W,hk,_,hj,hρ⟩ := hi.arbitrary_mesh hF a ha
  have hw : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hρ.convergence
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hρ.nondegenerate.2 0 f hf
    rw [hz, integral_dirac] at hx
    simp at hx
  obtain ⟨c,rfl⟩ := (multiple_on_mesh hS (probe_pos hν hS hf) (ha.subseq hk) hw.1 hn
    (hl.comp hk.tendsto_atTop) hv).symm
  have hd : ¬ DiagonalWick ρ := by
    intro hd
    obtain ⟨u,hu⟩ := hng
    apply hu
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_eval_const u).measurable
      (continuous_const_smul c.val).measurable]
    have he : (fun ω : Field 2 => ω u) ∘ (fun ω => c.val • ω) =
        (fun ω : Field 2 => ω (c.val • u)) := by
      funext ω
      rw [Function.comp_apply,map_smul]
      rfl
    rw [he]
    exact Pairing.gaussian_of_diagonal hν hF hρ hd _
  intro e he g hg
  rw [fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (pow_pos c.property 4)
    (strict_of_not_diagonal hν hF hj hρ hd e he g hg).2.1

private theorem disjoint_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q (3/2)) :
    ∃ F : Fin 2 → RealTest, (∀ i, F i ≠ 0 ∧ ∀ x, 0 ≤ F i x) ∧
      (∫ ω, ω (componentTest 0 (F 0)) * ω (componentTest 0 (F 1)) ∂Q.toMeasure) = 0 := by
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  let X : Config 2 2 := ![0,1]
  have hi : Function.Injective X := Matrix.injective_pair_iff_ne.mpr zero_ne_one
  obtain ⟨j,hj⟩ := (eventually_separate hi Rotation.radius_tendsto (Rotation.probes_bump X)).exists
  let F := Rotation.probes X j
  have hb := Rotation.probes_bump X j
  refine ⟨F,fun i => ⟨?_,(hb i).nonneg⟩,?_⟩
  · intro hz
    have ht := (hb i).mass
    change (∫ x, F i x) = 1 at ht
    simp [hz] at ht
  have hh := reading (n := 2) hm.1 hk ![0,0] F (fun i => (hb i).hasCompactSupport) hj
  have hz (x : Config 2 2) : kernel Q 2 ![0,0] x = 0 := by
    by_cases hx : Function.Injective x
    · exact word_zero_of_contact hν hS hf hQ ((contact_iff hν hS hf hQ).mpr hs)
        (by decide : 0 < 2) _ x hx
    simp only [kernel,ite_eq_right hx]
  have hi : integrate (kernel Q 2 ![0,0]) F = 0 := by
    unfold integrate
    have he : kernel Q 2 ![0,0] = fun _ => 0 := funext hz
    rw [he]
    simp
  simpa only [RealWord,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    using! hh.trans hi

theorem endpoint_gaussian (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q (3/2)) :
    ¬ HasNonGaussianMarginal Q := by
  obtain ⟨F,hF,hp⟩ := disjoint_pair hν hS hf hQ hs
  let g : Fin 4 → RealTest := ![F 0,F 0,F 0,F 1]
  have hg : IsQuartet g := by
    intro i
    fin_cases i <;> exact hF _
  let e : SpinSpace 2 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  intro hng
  have hn := strict_of_marginal hν hS hf hQ hng e he g hg
  have hpos := ((Bond.cluster_wick hν hS hf hQ).comparison (fun _ : Fin 4 => 0)
    (f := g) (fun i => (hg i).2)).1
  have hx (t : RealTest) : directionalTest e t = componentTest 0 t := rfl
  simp only [fourthCumulant,wickSum,hx] at hn
  change mixedMoment Q (fun i => componentTest 0 (g i)) -
    wickSum (fun i j => ∫ ω, ω (componentTest 0 (g i)) * ω (componentTest 0 (g j)) ∂Q.toMeasure) < 0 at hn
  have hw : wickSum (fun i j => ∫ ω, ω (componentTest 0 (g i)) *
      ω (componentTest 0 (g j)) ∂Q.toMeasure) = 0 := by
    simp [wickSum,g,hp]
  rw [hw,sub_zero] at hn
  exact hn.not_ge hpos

theorem marginal_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f) :
    HasNonGaussianMarginal Q ↔ ¬ Scales Q (3/2) :=
  ⟨fun h hs => endpoint_gaussian hν hS hf hQ hs h,
    fun hs => (strict_of_nonendpoint hν hS hf ht hQ hs).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
