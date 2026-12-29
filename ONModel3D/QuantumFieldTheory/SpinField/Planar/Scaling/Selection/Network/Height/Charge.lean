module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Compact
import Mathlib.Tactic.Linarith

/-! Decay of the physical space off the magnetic subspace. Each nonzero
energy level there contains a charged component, so it lies above one
of the bottom energies of the nontrivial charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Filter Selection.Threshold
open Thermal.Exclusion.Detection.Mixing (RegularHeat Resolution distinct energies finite_energies
  multiplier)
open scoped Topology InnerProductSpace

/-- The bottom energies are discrete, so a strict lower bound can be
improved by a fixed amount. -/
theorem exists_floor (P : Fiber) {a : ℝ} (h : ∀ d ∈ P.bottoms, a < d) :
    ∃ q > a, ∀ d ∈ P.bottoms, q ≤ d := by
  have hf : (P.bottoms ∩ Set.Iic (a+1)).Finite := by
    refine (finite_energies P (a+1)).subset ?_
    rintro _ ⟨⟨χ,rfl⟩,hd⟩
    exact ⟨hd,P.ground χ,P.eigen χ,P.ground_ne χ⟩
  have he : ∀ᶠ q in 𝓝[>] a, ∀ d ∈ P.bottoms ∩ Set.Iic (a+1), q ≤ d :=
    (hf.eventually_all).mpr fun d hd =>
      (eventually_le_nhds (h d hd.1)).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ q in 𝓝[>] a, a < q := self_mem_nhdsWithin
  obtain ⟨q,hq,hq',hq₁⟩ := (he.and (h₁.and
    ((eventually_le_nhds (lt_add_one a)).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨q,hq',fun d hd => ?_⟩
  rcases le_total d (a+1) with hle | hle
  · exact hq d ⟨hd,hle⟩
  · exact hq₁.trans hle

variable {P : Fiber} [CompleteSpace P.E] {q θ : ℝ}

omit [CompleteSpace P.E] in
private theorem heat_off {v : P.E} (hv : v ∈ P.magneticᗮ) : P.heat v ∈ P.magneticᗮ := by
  intro w hw
  have hm : P.heat w ∈ P.magnetic := P.mem_magnetic.mpr fun χ => by
    rw [← P.commute,P.mem_magnetic.mp hw χ,map_zero]
  exact (P.symmetric w v).symm.trans (hv _ hm)

/-- A function of the radial energy which is small above all bottoms is
small on the whole orthogonal complement of the magnetic subspace. -/
theorem off_magnetic (h : RegularHeat P) (hq : ∀ d ∈ P.bottoms, q ≤ d) (hθ : 0 ≤ θ)
    (A : P.E →L[ℝ] P.E) (c : ℝ → ℝ) (hA : ∀ e, ∀ v ∈ level P.heat e, A v = c e • v)
    (hc : ∀ e, q ≤ e → |c e| ≤ θ) {v : P.E} (hv : v ∈ P.magneticᗮ) : ‖A v‖ ≤ θ * ‖v‖ := by
  let K := P.magneticᗮ
  let : CompleteSpace K := (P.magnetic.isClosed_orthogonal).completeSpace_coe
  obtain ⟨r,hr⟩ := h.resolve v
  let w (e : ℝ) := K.starProjection (r.mode e)
  have hs₀ : HasSum r.mode v := by
    have h' := r.expansion 0
    rw [hr] at h'
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using h'
  have hs : HasSum w v := by
    have h' := K.starProjection.hasSum hs₀
    rwa [K.starProjection_eq_self_iff.mpr hv] at h'
  have hw (e : ℝ) : w e ∈ level P.heat e := by
    have he : P.heat (r.mode e) = Real.exp (-e) • r.mode e :=
      Module.End.mem_eigenspace_iff.mp (r.eigen e)
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change P.heat (K.starProjection (r.mode e)) = Real.exp (-e) • K.starProjection (r.mode e)
    rw [← map_smul,← he]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K)
      (heat_off (K.starProjection_apply_mem _)) fun z hz => ?_).symm
    rw [← map_sub]
    refine (P.symmetric _ z).trans ?_
    exact Submodule.starProjection_inner_eq_zero _ _ (heat_off hz)
  have hb (e : ℝ) (hne : w e ≠ 0) : q ≤ e := by
    have hn : w e ∉ P.magnetic := fun hm => hne
      (inner_self_eq_zero.mp ((K.starProjection_apply_mem (r.mode e)) _ hm))
    obtain ⟨χ,hχ⟩ := not_forall.mp (mt P.mem_magnetic.mpr hn)
    exact (hq _ ⟨χ,rfl⟩).trans (P.bottom_le (hw e) hχ)
  have hp (F : ℝ → P.E) (hF : ∀ e, F e ∈ level P.heat e) (T : Finset ℝ) :
      ‖∑ e ∈ T, F e‖^2 = ∑ e ∈ T, ‖F e‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
    exact fun j _ hj => distinct (hF i) (hF j) hj.symm
  refine le_of_tendsto_of_tendsto (((A.continuous.tendsto _).comp hs).norm)
    (hs.norm.const_mul θ) (.of_forall fun T => ?_)
  refine le_of_sq_le_sq ?_ (mul_nonneg hθ (norm_nonneg _))
  change ‖A (∑ e ∈ T, w e)‖^2 ≤ _
  rw [map_sum,Finset.sum_congr rfl fun e _ => hA e _ (hw e),
    hp _ (fun e => (level P.heat e).smul_mem _ (hw e)),mul_pow,hp _ hw,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hz : w e = 0
  · simp [hz]
  rw [norm_smul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc e (hb e hz)) 2)
    (sq_nonneg _)

/-- The nearest vector of an invariant closed range leaves only the
part of the input which is orthogonal to this range. -/
theorem of_split {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (J : E →ₗᵢ[𝕜] H) (A : H →L[𝕜] H) (hA : ∀ e, ∃ e', A (J e) = J e') (hθ : 0 ≤ θ)
    (h : ∀ w ∈ (LinearMap.range J.toLinearMap)ᗮ, ‖A w‖ ≤ θ * ‖w‖) (x : H) :
    ∃ e, ‖A x - J e‖ ≤ θ * ‖x‖ := by
  let K := LinearMap.range J.toLinearMap
  have hK : IsComplete (K : Set H) :=
    show IsComplete (Set.range J) from J.isometry.isUniformInducing.isComplete_range
  let : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨y,hy⟩ := K.starProjection_apply_mem x
  change J y = K.starProjection x at hy
  obtain ⟨e,he⟩ := hA y
  refine ⟨e,?_⟩
  have hx : A x - J e = A (Kᗮ.starProjection x) := by
    have ht := congrArg A (K.starProjection_add_starProjection_orthogonal x)
    rw [map_add,← hy,he] at ht
    rw [← ht,add_sub_cancel_left]
  rw [hx]
  exact (h _ (Kᗮ.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (Kᗮ.norm_starProjection_apply_le x) hθ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
