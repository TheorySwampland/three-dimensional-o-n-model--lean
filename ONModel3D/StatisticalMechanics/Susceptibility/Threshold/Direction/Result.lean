module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Interface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Connected

/-! The determinant identity forces the remote response to vanish.
Use both symmetric differences at the same pair of insertion positions,
differentiate the quotient only away from the diagonal, and test the
result against the normalized exterior window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

variable {m l : Pair} {f h : Triple} {x z : Point}

private theorem axis_ne_zero (d : Fin 3) : axis d ≠ 0 := by
  simpa only [axis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero d

private theorem cross (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z →
    m x z * h y x z = l x z * f y x z) (hxz : x ≠ z) {d : Fin 3}
    (hs : Slopes m l f h x z (axis d)) :
    m x z * fderiv ℝ (fun u => l u z) x (axis d) =
      l x z * fderiv ℝ (fun u => m u z) x (axis d) := by
  obtain ⟨r,A,c,hr,ht,hc,hf,hh⟩ := hs
  have ht' : Tendsto (fun j => r j • axis d) atTop (𝓝 0) := by
    simpa using ht.smul_const (axis d)
  have hp : Tendsto (fun j => x + r j • axis d) atTop (𝓝 x) := by
    simpa using ht'.const_add x
  have hn : Tendsto (fun j => x - r j • axis d) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub ht'
  have he := tendsto_nhds_unique_of_eventuallyEq
    (hh.const_mul (m x z)) (hf.const_mul (l x z)) (by
      filter_upwards [hp.eventually_ne hxz, hn.eventually_ne hxz] with j hj hk
      have hv := smul_ne_zero (hr j).ne' (axis_ne_zero d)
      have hm : x - r j • axis d ≠ x := by
        rw [sub_eq_add_neg, add_ne_left]
        exact neg_ne_zero.mpr hv
      simp only [difference, ← mul_div_assoc, mul_sub,
        hd _ _ _ hxz (add_ne_left.mpr hv) hj, hd _ _ _ hxz hm hk])
  rw [mul_left_comm (m x z), mul_left_comm (l x z)] at he
  exact mul_left_cancel₀ hc.ne' he

private theorem along {g : Point → ℝ} {e : Point} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t : ℝ => g (x + t • e)) (fderiv ℝ g x e) 0 := by
  have ha : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp)

private theorem diff_quotient (ht : Transfer m l f h) (hxz : x ≠ z) :
    DifferentiableAt ℝ (fun u => l u z / m u z) x := by
  simp_rw [div_eq_mul_inv]
  exact (ht.diff_l x z hxz).mul ((ht.diff_m x z hxz).inv (ht.pos x z hxz).ne')

private theorem quotient_zero (ht : Transfer m l f h)
    (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z)
    (hxz : x ≠ z) :
    fderiv ℝ (fun u => l u z / m u z) x = 0 := by
  have hm := ht.diff_m x z hxz
  have hl := ht.diff_l x z hxz
  have hp := (ht.pos x z hxz).ne'
  have hs (d : Fin 3) :
      fderiv ℝ (fun u => l u z / m u z) x (axis d) = 0 := by
    have hq := along (e := axis d) (diff_quotient ht hxz)
    have he := (along (e := axis d) hl).fun_div (along (e := axis d) hm) (by simpa using hp)
    have hcross := cross hd hxz (ht.slopes x z hxz d)
    refine (hq.unique he).trans ?_
    simp only [zero_smul, add_zero, mul_comm _ (m x z), hcross, sub_self, zero_div]
  ext u
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u, map_sum]
  unfold axis at hs
  simp [map_smul, hs]

/-- Directional transfer and the determinant identity kill every separated
two-point response. This argument only needs differentiability in the first leg. -/
theorem vanish (ht : Transfer m l f h)
    (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z)
    (hxz : x ≠ z) : l x z = 0 := by
  have hr : 1 < Module.rank ℝ Point := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank hr z).isPreconnected
  have hq : DifferentiableOn ℝ (fun u => l u z / m u z) {z}ᶜ := fun u hu =>
    (diff_quotient ht hu).differentiableWithinAt
  have he : (fun u => l u z / m u z) =ᶠ[𝓝[≠] z] fun _ => l x z / m x z := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact isClosed_singleton.isOpen_compl.is_const_of_fderiv_eq_zero hc hq
      (fun _ hw => quotient_zero ht hd hw) hu hxz
  have hz : 0 = l x z / m x z :=
    tendsto_nhds_unique_of_eventuallyEq (ht.small z) tendsto_const_nhds he
  exact (div_eq_zero_iff.mp hz.symm).resolve_right (ht.pos x z hxz).ne'

/-- A bounded amount of detector weight cannot have unit response if the
kernel vanishes everywhere off the diagonal. -/
theorem Window.nonzero (hw : Window l) : ∃ x z, x ≠ z ∧ l x z ≠ 0 := by
  obtain ⟨ι,K,L,s,p,w,C,hK,hL,hs,hw,hone⟩ := hw
  by_contra! hz
  suffices Tendsto (fun i => ∑ k ∈ s i, w i k * L i (p i k).1 (p i k).2) atTop (𝓝 0) from
    one_ne_zero (tendsto_nhds_unique hone this)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt hε C
  filter_upwards [hs,hw,Metric.tendstoUniformlyOn_iff.mp hL δ hδ] with i hi hC hLi
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hlt
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hδ.le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have h := hLi (p i k) (hi k hk)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [Function.uncurry, hz _ _ (hK _ (hi k hk)), Real.dist_eq,
    zero_sub, abs_neg] using h.le

theorem impossible (ht : Transfer m l f h)
    (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z)
    (hw : Window l) : False := by
  obtain ⟨_,_,hxz,hne⟩ := hw.nonzero
  exact hne (vanish ht hd hxz)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
