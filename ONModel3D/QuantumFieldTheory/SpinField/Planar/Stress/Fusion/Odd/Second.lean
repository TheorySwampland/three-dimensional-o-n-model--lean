module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.FirstBand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-!
# Two magnetic powers for a centered even word

At every exponent strictly below twice the magnetic energy, an
even word has the same band pairing as its vacuum component. Taking
the limit in the complementary semigroup estimate gives the endpoint
bound. This argument requires no finite-dimensional band hypothesis.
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
open Fusion.Cartesian (group group_perm group_map length_group)
open Fusion.Charge (reading Channel)
open Layer (eventually_unit)

namespace Second

variable {n m : ℕ} {p r : ℝ} {G : ScalarStressKernel 2 (Fin 2)}

variable {c : ℝ}

private theorem kernel (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) {x : Config 2 n} {y : Config 2 m}
    (he : Even n) (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    StationaryTerm p (fun s => s ^ ((n:ℝ) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) := by
  let t (b : Fin n → Bool) : Bool :=
    decide ((group x b false).length ≤ (group x b true).length)
  have hpos (b) : (group x b (!(t b))).length ≤ (group x b (t b)).length := by
    by_cases h : (group x b false).length ≤ (group x b true).length
    · simpa only [t,decide_eq_true h,Bool.not_true] using h
    simpa only [t,decide_eq_false h,Bool.not_false] using (not_le.mp h).le
  let F (b : Fin n → Bool) (d : Fin m → Bool) (s : ℝ) :=
    (coeff l b * coeff k d).re *
      (s ^ ((n:ℝ)*Δ) * reading K c (shrink s (group x b (t b)) ++ group y d (t b))
        (shrink s (group x b (!(t b))) ++ group y d (!(t b))))
  have hf (b d) : StationaryTerm p (F b d) := by
    have hh := charge hc hk hΔ hp ((group_perm x b (t b)).nodup_iff.mp
      (List.nodup_ofFn.mpr hi)) (Cartesian.group_nodup hj d (t b))
      (hpos b) (by rw [length_group]; exact he)
    simp only [← Nat.cast_add,length_group] at hh
    exact hh.const_mul _
  have ht := StationaryTerm.sum fun b => StationaryTerm.sum (hf b)
  have cp := hc.pos
  refine (ht.const_mul ((c^(m+n))⁻¹)).congr ?_
  filter_upwards [distinct_word hi hj] with s hs
  have hh := pair_kernel hc l k hs t
  rw [← inv_mul_cancel_left₀ (pow_pos cp (m+n)).ne'
    (K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))),hh,mul_left_comm (s^_)]
  simp only [group_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrArg ((c^(m+n))⁻¹ * ·) (mul_left_comm _ _ _)

private theorem stationary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hq : p < 2*Δ)
    (a : Word) (ha : Even a.length) :
    StationaryTerm p (fun s => ⟪vector (magneticExtension K) Δ a,
      flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a)⟫_ℝ) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hΔ : 0 < Δ := by linarith only [h.lower]
  obtain ⟨_,_,hw⟩ := Charge.exists_channel hν hS h
  have he := kernel hw h.primary hΔ hq a.label a.label ha a.distinct (Layer.centered_outer a)
  refine (he.const_mul (a.scale Δ)⁻¹).congr ?_
  filter_upwards [eventually_unit] with s hs
  have hi := Layer.normalized_read hc hb a a hs
  rw [Layer.normalized,smul_apply,real_inner_smul_right, sub_mul, one_mul,
    Real.rpow_sub hs.1,div_eq_mul_inv] at hi
  have hp := Real.rpow_pos_of_pos hs.1 Δ
  apply mul_left_cancel₀ (inv_ne_zero hp.ne')
  rw [hi]
  ring

private theorem difference (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {w : Space G Δ} (hw : StationaryTerm p (fun s => ⟪w,flow G Δ s w⟫_ℝ))
    (hr : UnitRadius r) :
    let y := w - flow G Δ r w
    Tendsto (fun s => s^(-p) * ⟪y,flow G Δ s y⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  intro y
  have hy : Tendsto (fun s => s^(-p) * ⟪w,flow G Δ s y⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    refine (hw.scale hr.1).congr' ?_
    filter_upwards [eventually_unit] with s hs
    dsimp only [y]
    rw [map_sub,inner_sub_right,flow_mul hc hb hs hr]
  have hh := hy.sub ((hy.comp (tendsto_scale hr.1)).div_const (r^(-p)))
  rw [zero_div,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_unit] with s hs
  dsimp only [Function.comp_apply]
  conv => rhs; rhs; lhs; unfold y
  rw [inner_sub_left,flow_inner hc hb hr hs, mul_comm r s,Real.mul_rpow hs.1.le hr.1.le]
  have hp := Real.rpow_pos_of_pos hr.1 (-p)
  field_simp

private theorem band_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {x y : Space G Δ} (hx : x ∈ Band G Δ p)
    (hy : Tendsto (fun s => s^(-p) * ⟪y,flow G Δ s y⟫_ℝ) (𝓝[>] 0) (𝓝 0)) :
    ⟪x,y⟫_ℝ = 0 := by
  have ht := hy.const_mul (‖x‖^2)
  rw [mul_zero] at ht
  apply sq_eq_zero_iff.mp
  refine le_antisymm (ge_of_tendsto ht ?_) (sq_nonneg _)
  filter_upwards [eventually_unit] with t h
  have hh := pow_le_pow_left₀ (abs_nonneg _) (band_estimate hc hb hx h.sqrt y) 2
  rw [sq_abs,mul_pow,mul_pow,flow_norm_sq hc hb h,sq ((Real.sqrt t)^(-p)),
    ← Real.mul_rpow (Real.sqrt_nonneg t) (Real.sqrt_nonneg t),
    Real.mul_self_sqrt h.1.le,mul_assoc] at hh
  exact hh

theorem test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : p < 2*Δ)
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Band (magneticExtension K) Δ p)
    (a : Word) (ha : Even a.length) :
    ⟪x,vector (magneticExtension K) Δ a⟫_ℝ = Vacuum.moment K a * ⟪x,Vacuum.unit K Δ⟫_ℝ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have ht := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (Vacuum.limit hν hS h a)
  rw [real_inner_smul_right] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_unit] with s hs
  have he := band_zero hc hb hx (difference hc hb (stationary hν hS h hp a ha) hs)
  rw [inner_sub_right] at he
  exact sub_eq_zero.mp he

def centered (K : Kernel 2) (Δ : ℝ) (a : Word) :=
  vector (magneticExtension K) Δ a - Vacuum.moment K a • Vacuum.unit K Δ

theorem orthogonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : p < 2*Δ)
    (a : Word) (ha : Even a.length) :
    centered K Δ a ∈ (Band (magneticExtension K) Δ p)ᗮ := by
  intro x hx
  rw [centered,inner_sub_right,real_inner_smul_right,test hν hS h hp hx a ha,sub_self]

theorem decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (a : Word) (ha : Even a.length) (hr : UnitRadius r) :
    ‖flow (magneticExtension K) Δ r (centered K Δ a)‖ ≤ r ^ (2*Δ) * ‖centered K Δ a‖ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hl : Tendsto (fun p : ℝ => r^p * ‖centered K Δ a‖) (𝓝[<] (2*Δ))
      (𝓝 (r^(2*Δ) * ‖centered K Δ a‖)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl hr.1.ne') |>.continuousWithinAt
      (x := 2*Δ) (s := Set.Iio (2*Δ)) |>.tendsto).mul_const _
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith only [h.lower] : 0 < 2*Δ)] with p hp
  exact Multiple.Expansion.orthogonal_decay hc hb hp.1.le hr (orthogonal hν hS h hp.2 a ha)

end Second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
