module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Domination

/-! # From coordinatewise limits to the joint limit for arbitrary positive widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Filter
open scoped Topology

variable {ι E X U : Type*} {a : ℝ}

theorem tendsto_width {x : ℝ} (hx : 0 < x) :
    Tendsto (Difference.width x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (Difference.width_pos hx)⟩
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have ht := h.const_mul x
  rw [mul_zero] at ht
  exact ht.congr (fun n => (div_eq_mul_inv x ((2:ℝ)^n)).symm)

variable [DecidableEq ι]

theorem widths_update (n : ι → ℕ) (i : ι) (k : ℕ) (u v : ι → UnitBand a)
    (huv : ∀ j, j ≠ i → u j = v j) :
    widths (Function.update n i k) v =
      Function.update (widths n u) i (Difference.width (v i).val k) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [widths]
  · simp only [widths,Function.update_of_ne hj,huv j hj]

variable [Fintype ι] [NormedAddCommGroup E] {F : (ι → ℝ) → X → E}

/-- The existence of each one-coordinate limit suffices. It need not
have a modulus uniform in any of the other widths. -/
theorem uniform_of_single {H : (ι → UnitBand a) × X → E}
    (ha : 0 < a)
    (h : TendstoUniformly (fun n (p : (ι → UnitBand a) × X) => F (widths n p.1) p.2) H atTop)
    (hs : ∀ (i : ι) (w : ι → ℝ), (∀ j, 0 < w j ∧ w j ≤ 2*a) → ∀ x, ∃ v : E,
      Tendsto (fun t => F (Function.update w i t) x) (𝓝[>] 0) (𝓝 v)) :
    ∃ g : X → E, TendstoUniformly F g (𝓝[Set.pi Set.univ (fun _ : ι => Set.Ioi (0:ℝ))] 0) := by
  let u₀ : ι → UnitBand a := fun _ => ⟨a,le_rfl,by linarith⟩
  let g : X → E := fun x => H (u₀,x)
  have he (i : ι) (u v : ι → UnitBand a) (x : X) (huv : ∀ j, j ≠ i → u j = v j)
      (n : ι → ℕ) :
      Tendsto (fun k => F (widths (Function.update n i k) u) x -
        F (widths (Function.update n i k) v) x) atTop (𝓝 0) := by
    obtain ⟨b,hb⟩ := hs i (widths n u) (fun j =>
      ⟨widths_pos ha n u j,widths_le ha n u j⟩) x
    have hu := hb.comp (tendsto_width (ha.trans_le (u i).property.1))
    have hv := hb.comp (tendsto_width (ha.trans_le (v i).property.1))
    simp only [widths_update n i _ u u (fun _ _ => rfl),widths_update n i _ u v huv]
    simpa only [sub_self,Function.comp_def] using hu.sub hv

  have hh : H = fun p => g p.2 := funext fun p =>
    limit_independent (V := fun _ : ι => UnitBand a) h he p.1 u₀ p.2
  rw [hh] at h
  exact ⟨g,uniform_widths ha h⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Contracting factors are removed first, then the remaining first
difference on every axis is summed over the whole rectangle. -/
theorem uniform_limit_of_perm {f : (ι → ℕ) → U → E}
    {l : List (ι × ℝ)} (b : List (ι × ℝ)) (a : List ι)
    (hp : l.Perm (b ++ a.map (fun i => (i,(1:ℝ)))))
    (hb : ∀ z ∈ b, 0 ≤ z.2 ∧ z.2 < 1) (ha : a.Nodup) (hall : ∀ i, i ∈ a)
    (h : Dominated (applyList l f)) :
    ∃ g, TendstoUniformly f g atTop := by
  rw [applyList_perm hp,applyList_append] at h
  exact uniform_limit a ha hall (dominated_of_applyList b hb h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
