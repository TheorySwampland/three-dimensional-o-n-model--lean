module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Letter

/-! Compare the grid with step size s to the original moving
centers. For fixed s the endpoint error is eventually less than
two such steps in every coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {s : ℝ} {m n : ℕ}
    {x y : ι → Fin m → Site}

private theorem discrepancy (hs : 0 < s) (u : ℝ) : |(⌊u*s⁻¹⌋:ℝ)*s-u| < 2*s := by
  rw [← div_eq_mul_inv,abs_lt]
  have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (u/s))
  have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (u/s))
  constructor <;> linarith

theorem rounding (hn : Tendsto N l atTop) (hs : 0 < s)
    (e : Fin n ≃ Fin m × Fin 3) (v : Fin n → ℝ)
    (hy : ∀ k j, Tendsto (fun i => (y i k j:ℝ)/N i - (x i k j:ℝ)/N i)
      l (𝓝 (v (e.symm (k,j))))) :
    ∀ᶠ i in l, ∀ k, move e ⌊s*N i⌋₊ (x i) (fun j => ⌊v j*s⁻¹⌋) k - y i k ∈
      QFTModel.ONModel3D.box ⌊2*s*N i⌋₊ := by
  have hg : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have h₁ : Tendsto (fun i => (⌊s*N i⌋₊:ℝ)/N i) l (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs.le).comp hg
  have h₂ : Tendsto (fun i => (⌊2*s*N i⌋₊:ℝ)/N i) l (𝓝 (2*s)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 2*s)).comp hg
  refine eventually_all.mpr fun k => ?_
  have he (j : Fin 3) : ∀ᶠ i in l,
      ‖(move e ⌊s*N i⌋₊ (x i) (fun b => ⌊v b*s⁻¹⌋) k - y i k) j‖ ≤
        (⌊2*s*N i⌋₊:ℝ) := by
    let u := v (e.symm (k,j))
    have h₃ := ((h₁.const_mul (⌊u*s⁻¹⌋:ℝ)).sub (hy k j)).abs
    filter_upwards [h₃.eventually_lt h₂ (discrepancy hs u),hg.eventually (eventually_gt_atTop 0)]
      with i hi hp
    rw [← mul_div_assoc,← sub_div,← sub_div,abs_div,abs_of_pos hp,
      div_lt_div_iff_of_pos_right hp] at hi
    rw [Pi.sub_apply,move,Int.norm_eq_abs,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    refine (le_of_eq (congrArg abs ?_)).trans hi.le
    unfold u
    ring
  filter_upwards [eventually_all.mpr he] with i hi
  exact Critical.mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
