module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Band

/-!
# The fixed radial vector and the first band

The constant term of every magnetic word is carried by the empty
word. A two-scale comparison of the self-pairing gives strong
convergence to this vector, so the fixed subspace is one-dimensional.
At the first magnetic cutoff only the two center states are added.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Stress.Geometry Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Vacuum

abbrev emptyWord : Word where
  length := 0
  label := Fin.elim0
  point := Fin.elim0
  distinct := fun i => i.elim0
  nonzero := fun i => i.elim0
  inside := fun i => i.elim0

def unit (K : Kernel 2) (Δ : ℝ) := vector (magneticExtension K) Δ emptyWord

def moment (K : Kernel 2) (a : Word) := K a.length a.label a.point

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Eigen (magneticExtension K) Δ 0 (unit K Δ) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  intro s hs
  rw [unit,flow_vector hc hb hs,orbit,scaled,Real.rpow_zero,one_smul,
    vector_eq_state,show s • emptyWord.point = emptyWord.point from
      funext fun i => Fin.elim0 i]
  rw [show energy Δ emptyWord.length s = 1 from pow_zero _,one_smul]

theorem pairing_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (b : Word) :
    ⟪vector (magneticExtension K) Δ b,unit K Δ⟫_ℝ =
      (b.scale Δ)⁻¹ * K b.length b.label b.outer := by
  rw [unit,inner_vector (magneticExtension_conformal hν hS h),pairing]
  have he : spin (magneticExtension K) = K :=
    funext fun m => funext (magneticExtension_spin K m)
  rw [he]
  have hl : Fin.append b.label emptyWord.label = b.label :=
    Fin.append_right_nil b.label emptyWord.label rfl
  have hp : Fin.append b.outer emptyWord.point = b.outer :=
    Fin.append_right_nil b.outer emptyWord.point rfl
  erw [hl,hp]
  rfl

theorem self (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ⟪unit K Δ,unit K Δ⟫_ℝ = 1 := by
  obtain ⟨_,_,hc⟩ := Charge.exists_channel hν hS h
  have hs := Cartesian.spin_limit (m := 0) hc emptyWord.label emptyWord.outer_distinct
  have h₀ : K emptyWord.length emptyWord.label emptyWord.outer = 1 := by
    have hh := tendsto_nhds_unique hs (tendsto_const_nhds (x := (1:ℝ)) |>.congr
      (fun _ => by simp [spinMoment]))
    simpa only [pow_zero,one_mul] using! hh
  change ⟪vector (magneticExtension K) Δ emptyWord,unit K Δ⟫_ℝ = 1
  rw [pairing_unit hν hS h,h₀]
  rw [show emptyWord.scale Δ = 1 from Fin.prod_univ_zero _,inv_one,one_mul]

private theorem odd_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length) :
    moment K a = 0 := by
  obtain ⟨w,c,hc⟩ := Charge.exists_channel hν hS h
  have hh := Product.kernel hc a.label a.distinct 1 true
  rw [Complex.one_re,one_mul] at hh
  have hp := hc.pos
  apply (mul_eq_zero.mp (hh.symm.trans (Finset.sum_eq_zero ?_))).resolve_left (pow_pos hp _).ne'
  intro b _
  have hi := (Cartesian.group_perm a.point b true).nodup_iff.mp (List.nodup_ofFn.mpr a.distinct)
  rw [hc.unbalanced hi ?_,mul_zero]
  have he := Cartesian.length_group a.point b true
  obtain ⟨k,hk⟩ := ha
  omega

theorem weak (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a b : Word) :
    Tendsto (fun s => ⟪vector (magneticExtension K) Δ b,
      flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a)⟫_ℝ)
      (𝓝[>] 0) (𝓝 (moment K a * ⟪vector (magneticExtension K) Δ b,unit K Δ⟫_ℝ)) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hΔ : 0 < Δ := by linarith only [h.lower]
  rcases Nat.even_or_odd a.length with ha|ha
  · obtain ⟨_,_,hw⟩ := Charge.exists_channel hν hS h
    have ht := (Product.cluster hw h.primary hΔ a.label b.label ha a.distinct
      (Layer.centered_outer b)).const_mul (b.scale Δ)⁻¹
    rw [pairing_unit hν hS h,moment,mul_left_comm]
    refine ht.congr' ?_
    filter_upwards [Layer.eventually_unit] with s hs
    have he := Layer.normalized_read hc hb a b hs
    rw [Layer.normalized,smul_apply,real_inner_smul_right,sub_mul,one_mul,
      Real.rpow_sub hs.1,div_eq_mul_inv] at he
    apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos hs.1 Δ).ne')
    rw [he]
    ring
  have ht : Tendsto (fun s : ℝ => s^Δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hΔ.ne'] using
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const (p := Δ) (Or.inr hΔ.le)
  have hl := ht.smul (Magnet.strong_projection hν hS h a ha)
  rw [zero_smul] at hl
  have hh := (tendsto_const_nhds (x := vector (magneticExtension K) Δ b)).inner (𝕜 := ℝ) hl
  rw [inner_zero_right] at hh
  rw [odd_moment hν hS h a ha,zero_mul]
  refine hh.congr' ?_
  filter_upwards [Layer.eventually_unit] with s hs
  rw [Layer.normalized,smul_apply,smul_inv_smul₀ (Real.rpow_pos_of_pos hs.1 _).ne']

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) :
    Tendsto (fun s => flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a))
      (𝓝[>] 0) (𝓝 (moment K a • unit K Δ)) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  let v := vector (magneticExtension K) Δ a - moment K a • unit K Δ
  have hl (b : Word) : Tendsto (fun s => ⟪vector (magneticExtension K) Δ b,
      flow (magneticExtension K) Δ s v⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    have ht := (weak hν hS h a b).sub_const
      (moment K a * ⟪vector (magneticExtension K) Δ b,unit K Δ⟫_ℝ)
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [Layer.eventually_unit] with s hs
    dsimp only [v]
    rw [map_sub,map_smul,fixed hν hS h s hs,Real.rpow_zero,one_smul,inner_sub_right,
      real_inner_smul_right]
  have ht := (hl a).sub ((hl emptyWord).const_mul (moment K a))
  rw [mul_zero,sub_zero] at ht
  have hm : Tendsto (fun s : ℝ => s*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using hi.mul hi
    filter_upwards [Layer.eventually_unit] with s hs using mul_pos hs.1 hs.1
  have hz := (ht.comp hm).sqrt
  rw [Real.sqrt_zero] at hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hz.congr' ?_
  filter_upwards [Layer.eventually_unit] with s hs
  have he : flow (magneticExtension K) Δ s v =
      flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a) - moment K a • unit K Δ := by
    dsimp only [v]
    rw [map_sub,map_smul,fixed hν hS h s hs,Real.rpow_zero,one_smul]
  rw [← he,← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,
    flow_inner hc hb hs hs]
  dsimp only [Function.comp_apply,v,unit]
  rw [inner_sub_left,real_inner_smul_left]

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
