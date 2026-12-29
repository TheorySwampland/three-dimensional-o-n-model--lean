module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Letter
public import Mathlib.Order.Filter.Curry

/-! At a physical step size s, a coordinate path is rounded in
units of s. The whole path stays within the allotted margin as soon
as the prescribed displacement and s are both sufficiently small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {m n : ℕ} {r s u : ℝ} {z : ℤ}

private theorem unit_interval (h : z ∈ Set.uIcc 0 ⌊u*s⁻¹⌋) (hs : 0 < s) :
    |(z:ℝ)| * s ≤ |u| + s := by
  have hu : |z| ≤ |⌊u*s⁻¹⌋| := by
    rcases le_total 0 ⌊u*s⁻¹⌋ with h₁ | h₁
    · rw [Set.uIcc_of_le h₁,Set.mem_Icc] at h
      rw [abs_of_nonneg h.1,abs_of_nonneg h₁]
      exact h.2
    rw [Set.uIcc_of_ge h₁,Set.mem_Icc] at h
    rw [abs_of_nonpos h.2,abs_of_nonpos h₁]
    exact neg_le_neg h.1
  have hv : |(z:ℝ)| ≤ |(⌊u*s⁻¹⌋:ℝ)| := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_right hv hs.le).trans ?_
  rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs]
  have h₁ := (mul_le_mul_of_nonneg_right (Int.floor_le (u*s⁻¹)) hs.le)
  have h₂ := (mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u*s⁻¹)) hs)
  rw [mul_assoc,inv_mul_cancel₀ hs.ne',mul_one] at h₁ h₂
  rw [add_mul,one_mul] at h₂
  rw [abs_le]
  constructor <;> linarith [le_abs_self u,neg_le_abs u]

theorem movement (e : Fin n ≃ Fin m × Fin 3) (N : ℕ) (x : Fin m → Site)
    (hs : 0 < s) (hr : s ≤ r/2) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ r/2)
    (z : Fin n → ℤ) (hz : ∀ i, z i ∈ Set.uIcc 0 ⌊v i*s⁻¹⌋) (k : Fin m) :
    dist (move e ⌊s*N⌋₊ x z k) (x k) ≤ r*N := by
  have hp : 0 < r := by linarith
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let i := e.symm (k,j)
  rw [Pi.sub_apply,move,add_sub_cancel_left,Int.norm_eq_abs,Int.cast_mul,Int.cast_natCast,
    abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ⌊s*N⌋₊ from Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ s*N))
    (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (unit_interval (hz i) hs).trans ((add_le_add (hv i) hr).trans_eq (add_halves r))

variable {ι κ : Type*} {l : Filter ι} {f : Filter κ} {a : κ → ℝ} {t : ℝ}

def ticks (ι : Type*) (a : κ → ℝ) (v : Fin n → ℝ) (t u : ℝ) (z : κ × ι) :=
  fun i => ⌊(u-t)*v i*(a z.1)⁻¹⌋

theorem short_paths (e : Fin n ≃ Fin m × Fin 3) (N : ι → ℕ) (x : ι → Fin m → Site)
    (hr : 0 < r) (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (v : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∀ᶠ j in f.curry l, ∀ z : Fin n → ℤ,
      (∀ i, z i ∈ Set.uIcc (ticks ι a v t t j i) (ticks ι a v t u j i)) →
      ∀ k, dist (move e ⌊a j.1*N j.2⌋₊ (x j.2) z k) (x j.2 k) ≤ r*N j.2 := by
  have hv (i) : ∀ᶠ u in 𝓝 t, |(u-t)*v i| ≤ r/2 := by
    have he := ((show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id).sub_const t).mul_const (v i)
    exact he.abs.eventually_le_const (by simpa using half_pos hr)
  filter_upwards [eventually_all.mpr hv] with u hu
  refine eventually_curry_iff.mpr ?_
  filter_upwards [ha,hs.eventually_le_const (half_pos hr)] with j hj h₁
  refine .of_forall fun i z hz => movement e _ _ hj h₁ _ hu z ?_
  simpa only [ticks,sub_self,zero_mul,Int.floor_zero] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
