module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! A single nonzero two-point reading suffices for reconstruction
at arbitrary dose. It detects nonzero variance of a compact smear,
which fixes the relative scalar of a box-normalized subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Reheat.Reconstruction (box_ratio exists_joint realize)
open FirstZero.Ball (RealWord Analytic)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {x : Config 2 2}

theorem variance (hr : FirstZero.RegularLaw P) (hx : Function.Injective x)
    (hn : Equator.Magnetic.kernel P 2 ![0,0] x ≠ 0) :
    ∃ f : RealTest, f ≠ 0 ∧ 0 < ∫ ω, (ω (componentTest 0 f)) ^ 2 ∂P.toMeasure := by
  by_contra! he
  have hz (f : RealTest) : ∀ᵐ ω ∂P.toMeasure, ω (componentTest 0 f) = 0 := by
    by_cases hf : f = 0
    · have hu : componentTest (N := 2) 0 f = 0 := by
        ext1 y
        rw [componentTest_apply,hf]
        exact zero_smul ℝ _
      simp [hu]
    have hi : Integrable (fun ω : Field 2 => (ω (componentTest 0 f)) ^ 2) P.toMeasure := by
      simpa only [sq] using hr.products.pair (componentTest 0 f) (componentTest 0 f)
    have hu := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
      ((he f hf).antisymm (integral_nonneg fun _ => sq_nonneg _))
    filter_upwards [hu] with ω hω
    exact sq_eq_zero_iff.mp hω
  apply hn
  simp only [Equator.Magnetic.kernel,ite_eq_left hx]
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr fun j => ?_
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [hz (Rotation.probes x j 0)] with ω hω
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,hω,zero_mul,Pi.zero_apply]

theorem reconstructs (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P) (hx : Function.Injective x)
    (hn : Equator.Magnetic.kernel P 2 ![0,0] x ≠ 0) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs P M W ∧
      RepresentsSeparated M (Equator.Magnetic.kernel P) ∧ Analytic (Equator.Magnetic.kernel P) := by
  obtain ⟨f,hf,hv⟩ := variance (regular hS hT hq h) hx hn
  have ha : Vanishing (mesh u h.pos) := vanishing_reciprocal h.strict h.pos
  obtain ⟨k,r,hk,hr,_,hl⟩ := box_ratio hS ha (field hS hT hq h) hf hv
  obtain ⟨M,hm,hj⟩ := exists_joint (ha.subseq hk) hl
  obtain ⟨W,hw⟩ := realize (ha.subseq hk) hl hm hj
  have hu := reconstructs_smul hw ⟨r⁻¹,inv_pos.mpr hr⟩
  have he : (P.map (fun ω => r • ω)).map (fun ω => r⁻¹ • ω) = P := by
    rw [map_smul_map_smul,inv_mul_cancel₀ hr.ne']
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [he] at hu
  obtain ⟨_,hd,h'⟩ := FirstZero.Ball.exists_analytic hu
  exact ⟨_,_,hu,Equator.Magnetic.represents hu.1 hd,Equator.Magnetic.analytic hu.1 hd h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
