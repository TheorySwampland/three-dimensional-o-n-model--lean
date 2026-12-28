module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Definition

/-! The dyadic box unit differs from the magnetic field unit by a
positive factor on a single subsequence. Regular variation restores
all fixed physical reporting distances on this same subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

open Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

private theorem mesh_radius {n : ℕ} (hn : 0 < n) : meshRadius (mesh n) = n := by
  have h : (mesh n).val ≤ 1 := by
    rw [mesh_val hn,inv_le_one₀ (by positivity)]
    exact_mod_cast hn
  rw [meshRadius_eq_floor h,mesh_val hn,inv_inv,Nat.floor_natCast]

private theorem scale_eq (hν : IsFreeBoundaryState betaChi ν) {n : ℕ} (hn : 0 < n) :
    Grid.normalization ν n * (n:ℝ)^3 =
      (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
        (mesh (2*n))).val / Real.sqrt 8 := by
  have h₁ : 0 < 2*n := by omega
  have h₂ := Threshold.boxSum_pos hν (2*n)
  have h₃ := Real.sqrt_pos.mpr
    (by positivity : 0 < (n:ℝ)^3 * boxSum ν (2*n))
  have h₄ := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 8)
  simp only [varianceUnit,Grid.normalization,Critical.amplitude,mesh_radius h₁,mesh_val h₁,
    Nat.floor_natCast,Nat.cast_mul,Nat.cast_ofNat,← Threshold.boxSum_eq]
  rw [show ((2:ℝ)*n)^3 * boxSum ν (2*n) = 8 * ((n:ℝ)^3 * boxSum ν (2*n)) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
  field_simp
  norm_num [Real.sq_sqrt]

private theorem base_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto
      (fun j => Grid.normalization ν (m j) * (m j:ℝ)^3 / (z (mesh (2*m j))).val)
      atTop (𝓝 r) := by
  let a := fun n : ℕ => mesh (2*n)
  let w := varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  have ha : Tendsto a atTop atBot :=
    (Ratio.tendsto_atBot_of_vanishing mesh_vanishing).comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n two_pos) tendsto_id)
  obtain ⟨L,U,hL,_,hu⟩ := probe_comparable hν hS plateau_ne_zero
  have hb : ∀ᶠ n in atTop, (w (a n)).val * Scaling.probeNorm ν S plateau (a n) ∈ Set.Icc L U :=
    ha.eventually hu
  obtain ⟨b,hb',m,hm,ht⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have hp : 0 < b := hL.trans_le hb'.1
  have hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ :=
    ⟨h.convergence.1.comp ha, fun n f => ⟨(h.convergence.2 n f).1,
      fun j => (h.convergence.2 n f).2.1 _,(h.convergence.2 n f).2.2.comp ha⟩⟩
  have ht' := (tendsto_probe_factor hS hl plateau).comp hm.tendsto_atTop
  have hd := Real.sqrt_pos.mpr (h.nondegenerate.2 0 plateau plateau_ne_zero)
  refine ⟨_,div_pos (div_pos hp hd) (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 8)),
    m,hm,((ht.div ht' hd.ne').div_const (Real.sqrt 8)).congr' ?_⟩
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0),
    (ha.comp hm.tendsto_atTop).eventually (probe_pos hν hS plateau_ne_zero)] with j hj hj'
  simp only [Pi.div_apply,Function.comp_apply] at hj' ⊢
  rw [scale_eq hν hj,mul_div_mul_right _ _ hj'.ne',div_right_comm]

theorem exists_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    ∃ c : ℝ, ∃ m : ℕ → ℕ, Unit ν z Δ c m := by
  obtain ⟨r,hr,m,hm,ht⟩ := base_limit hν hS h
  refine ⟨r * 2^Δ,m,mul_pos hr (Real.rpow_pos_of_pos two_pos _),hm,fun a => ?_⟩
  have hp : 0 < a.val := a.property
  have ha : Tendsto (fun j => mesh (2*m j)) atTop atBot :=
    (Ratio.tendsto_atBot_of_vanishing mesh_vanishing).comp
      (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (m j) two_pos) hm.tendsto_atTop)
  have he := (tendsto_inverse_magnetic_ratio hν hS h (twice a)).comp ha
  have hh := (ht.mul he).div_const (a.val^3)
  rw [show (twice a).val = 2*a.val by rfl,Real.mul_rpow zero_le_two hp.le,
    show r * (2 ^ Δ * a.val ^ Δ) / a.val ^ 3 = r * 2 ^ Δ * a.val ^ (Δ-3) by
      rw [Real.rpow_sub hp,show a.val ^ (3:ℝ) = a.val ^ (3:ℕ) by norm_cast]
      ring] at hh
  refine hh.congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
  simp only [Function.comp_apply,conversion,spacing_val a hj]
  have hz := (z (mesh (2*m j))).property
  have hu := (z (spacing a (m j))).property
  change 0 < (z _).val at hz hu
  change Grid.normalization ν (m j) * (m j:ℝ)^3 / (z (mesh (2*m j))).val *
      ((z (mesh (2*m j))).val / (z (spacing a (m j))).val) / a.val^3 = _
  field_simp

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
