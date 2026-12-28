module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Prim

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Below energy one there is no nonzero lowered vector. The degree-one
scaling identity for the translation is used only on the dense test
domain, after which its compressed bound suffices. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem shrink_mul (Δ : ℝ) (ht : UnitRadius t) (hs : UnitRadius s) (f : Raw) :
    shrink Δ ht (shrink Δ hs f) = shrink Δ (ht.mul hs) f := by
  have he : (shrink Δ ht).comp (shrink Δ hs) = shrink Δ (ht.mul hs) := by
    apply lin_eq
    intro a
    rw [LinearMap.comp_apply,shrink_raw,map_smul,shrink_raw,shrink_raw,smul_smul,
      energy_mul Δ _ ht.1 hs.1,mul_comm]
    have hw : ht.word (hs.word a) = (ht.mul hs).word a := by
      simp [UnitRadius.word,Good.word]
      exact smul_smul t s a.point
    rw [hw]
    rfl
  exact DFunLike.congr_fun he f

theorem flow_P (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (i : Fin 3) (f : Raw) :
    flow G Δ t (P₀ G Δ i f) = t • P₀ G Δ i (shrink Δ ht f) := by
  apply inner_lift_ext
  intro g
  have he := move_P hc ht unit_one i g f
  rw [shrink_one,shrink_congr Δ (ht.mul unit_one) ht (mul_one _)] at he
  rw [real_inner_comm,← flow_symm hc hb ht,flow_lift hc hb ht,he,real_inner_smul_left,
    real_inner_comm (P₀ G Δ i _)]

def Lowest (x : Space G Δ) : Prop := ∀ i : Fin 3, ∀ f : Raw, ⟪x,P₀ G Δ i f⟫_ℝ = 0

theorem Lowest.descend (h : Lowest x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) :
    lowered G Δ ht.radius i x = 0 := by
  apply inner_lift_ext
  intro f
  rw [lowered_adjoint hc hb hu ht]
  change ⟪flow G Δ t x,P₀ G Δ i f⟫_ℝ = _
  rw [flow_symm hc hb ht.radius,flow_P hc hb ht.radius,
    real_inner_smul_right,h i _,mul_zero,inner_zero_left]

theorem low_primary (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (hx : x ∈ Band G Δ p) (hp : p < 1) : Lowest x := by
  intro i f
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨C,hC⟩ := P_controlled hc hb hu hr i
  have he : Tendsto (fun s : ℝ => r*s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s)
        (𝓝[>] 0) (𝓝 0)).const_mul r
  have hm : Tendsto (fun s : ℝ => ‖x‖ * (r*s)^(1-p) * (|C| * ‖lift G Δ f‖))
      (𝓝[>] 0) (𝓝 0) := by

    have hq := ((Real.continuous_rpow_const (sub_pos.mpr hp).le).tendsto 0).comp he
    simpa only [Function.comp_def,Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero,zero_mul]
      using (hq.const_mul ‖x‖).mul_const (|C| * ‖lift G Δ f‖)
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hm ?_
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), UnitRadius s :=
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)).mono fun _ h => h.le)
  filter_upwards [hs] with s hs
  have ht := hr.radius.mul hs
  refine (band_estimate hc hb hx ht (P₀ G Δ i f)).trans ?_
  rw [flow_P hc hb ht, norm_smul_of_nonneg ht.1.le, ← shrink_mul Δ hr.radius hs]
  have hB : ‖P₀ G Δ i (shrink Δ hr.radius (shrink Δ hs f))‖ ≤ |C| * ‖lift G Δ f‖ := by
    refine (hC (shrink Δ hs f)).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    rw [lift_shrink]
    exact S_contract hc hb hs f
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB ht.1.le)
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add ht.1, Real.rpow_one]
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
