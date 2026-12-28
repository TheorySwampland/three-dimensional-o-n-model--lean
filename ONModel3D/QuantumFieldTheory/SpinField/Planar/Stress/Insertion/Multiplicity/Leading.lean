module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Recenter

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Pass from the annulus supporting the flux to any nonzero direction
and from exterior words to arbitrary separated magnetic data. -/

open WardFlux WardFlux.Single
open ScalarStressKernel

variable {G H : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2}
    {n : ℕ} {x : Point 2} {y : Config 2 n}

open Stress.Visible.Spin

theorem ray_transition (hu : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • u ∈ transition := by
  let p := ‖u‖⁻¹
  let f := fun t : ℝ => mask (t • u)
  let d := fun t : ℝ => fderiv ℝ mask (t • u) u
  have hp : 0 < p := inv_pos.mpr (norm_pos_iff.mpr hu)
  have h₀ : f 0 = 0 := by
    simp only [f,zero_smul]
    exact (gate_near 4 0).eq_of_nhds
  have h₁ : f p = 1 := by
    apply gate_one
    rw [dist_zero_right,norm_smul_of_nonneg hp.le,show p = ‖u‖⁻¹ by rfl,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    norm_num [width]
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have h := (mask_smooth.differentiable (by simp) (t • u)).hasFDerivAt
    have he : HasDerivAt (fun s : ℝ => s • u) u t := by
      simpa using (hasDerivAt_id' t).smul_const u
    exact h.comp_hasDerivAt t he
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope f d hp
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  refine ⟨c,hc.1,?_⟩
  by_contra hn
  have hz : fderiv ℝ mask (c • u) = 0 := image_eq_zero_of_notMem_tsupport hn
  change fderiv ℝ mask (c • u) u = _ at h
  rw [hz,zero_apply,h₀,h₁,sub_zero,sub_zero] at h
  exact (one_div_pos.mpr hp).ne h

theorem ExteriorLimit.entry_limit (h : ExteriorLimit G) (hp : G.IsPrimary (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (hy : Function.Injective (Fin.cons 0 y))
    (hu : u ≠ 0) (a b : Fin 3) :
    Tendsto (fun s : ℝ => s^3 * entry G (Fin.cons i l) (Fin.cons 0 y) a b (s • u))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hd⟩ := has_scale hy
  obtain ⟨c,hc,ht⟩ := ray_transition hu
  have hm : magnify r (0,y) = r • y := by funext k; simp [magnify]
  rw [hm] at hd
  have hz : Function.Injective (r • y) :=
    fun _ _ he => (Fin.cons_injective_iff.mp hy).2 (smul_right_injective _ hr.ne' he)
  let w := external l hz hd
  have h₀ := h i a b (c • u) ht w
  have h₁ : Tendsto (fun t : ℝ => (r/c)*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul (r/c)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (div_pos hr hc) ht
  let e : ℝ := -(3 + ((n+1:ℕ):ℝ)*Δ)
  have h₂ := (h₀.comp h₁).div_const ((r/c)^3 * r^e)
  rw [zero_div] at h₂
  refine h₂.congr' ?_
  filter_upwards [stress_eventually hy 0 hu] with s hs
  rw [Fin.cons_zero,zero_add] at hs
  have he : w.outer = r • y := external_outer l hz hd
  have h₃ : Fin.cons (0 : Point 2) (r • y) = r • (Fin.cons (0 : Point 2) y : Config 2 (n+1)) := by
    funext k
    cases k using Fin.cases <;> simp
  have h₄ : (r/c*s) • c • u = r • s • u := by
    rw [smul_smul,smul_smul,mul_right_comm,div_mul_cancel₀ _ hc.ne']
  rw [Function.comp_apply,he,h₄]
  change ((r/c*s)^3 * entry G (Fin.cons i l) (Fin.cons 0 (r • y)) a b (r • s • u)) / _ = _
  rw [h₃]
  rw [entry_scale hp hr (Fin.cons i l) hs,mul_pow]
  have he' := (Real.rpow_pos_of_pos hr e).ne'
  have hq := (div_pos hr hc).ne'
  change ((r/c)^3 * s^3 * (r^e * _)) / _ = _
  field_simp

theorem active_expansion (V : Family (Space G Δ)) (l : Fin n → Fin 2)
    (y : Config 2 n) (x : Point 2) (A : Tensor) :
    singleStress (active G Δ V) A l y x =
      ∑ a, ∑ b, A a b * entry (active G Δ V) l y a b x := by
  simp only [singleStress,active_cons,polarize,map_sum,map_smul,smul_eq_mul,active_entry]

theorem ExteriorLimit.leading {V : Family (Space G Δ)}
    (h : ExteriorLimit (active G Δ V)) (hp : (active G Δ V).IsPrimary (fun _ => Δ))
    (hr : Recentered (active G Δ V)) :
    Leading (active G Δ V) (fun _ _ _ => 0) Δ := by
  intro m l z hz i u hu A _
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let p : Fin (m+1) → Fin 2 := Fin.cons (l i) (remove i l)
    let y : Config 2 (m+1) := Fin.cons (0 : Point 2) (recenter i z)
    have he (a b : Fin 3) :
        Tendsto (fun s : ℝ => A a b * (s^3 * entry (active G Δ V) p y a b (s • u)))
          (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using
        (h.entry_limit hp (l i) (remove i l) (recenter_distinct hz i) hu a b).const_mul (A a b)
    have hv := tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ => he a b
    simp only [Finset.sum_const_zero] at hv
    rw [zero_mul]
    refine hv.congr' ?_
    filter_upwards [stress_eventually hz i hu] with s hs
    rw [hr l i hs A,active_expansion,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
