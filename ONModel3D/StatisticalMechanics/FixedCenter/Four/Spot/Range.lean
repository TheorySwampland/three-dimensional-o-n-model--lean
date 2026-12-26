module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Level

/-! Parameters of the disjoint squared-radius lifts used in the annular comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

structure Allow (C δ : ℝ) : Prop where
  one : 1 ≤ C
  pos : 0 < δ
  half : δ ≤ 1/2
  small : δ*C^2 ≤ 1
  lower : 65536 * size C ^ 2 ≤ δ

theorem size_pos (hc : 1 ≤ C) : 0 < size C := by unfold size; positivity

theorem size_le (hc : 1 ≤ C) : size C ≤ 1 / C :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem allow (hc : 1 ≤ C) (hd : 65536 * size C ^ 2 ≤ δ) (hu : δ ≤ 65537 * size C ^ 2) :
    Allow C δ := by
  have hs := size_pos hc
  have hh : (65537 * size C ^ 2) * C^2 ≤ 1/2 := by
    have hc' : 0 < C := by linarith
    unfold size
    field_simp
    norm_num
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) hd
  have h := (mul_le_mul_of_nonneg_right hu (sq_nonneg C)).trans hh
  exact ⟨hc,hp,(le_mul_of_one_le_right hp.le (one_le_pow₀ hc)).trans h,
    h.trans (by norm_num),hd⟩

theorem stretch (h : Allow C δ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (hsize : r ≤ size C) (he : r'^2 = (1-δ)*r^2 + δ) : 256 ≤ r'/r := by
  rw [le_div_iff₀ hr]
  apply (sq_le_sq₀ (by positivity) hr').mp
  rw [mul_pow, he,show (256:ℝ)^2 = 65536 by norm_num]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hsize 2) (by norm_num)).trans
    (h.lower.trans ?_)
  exact le_add_of_nonneg_left (mul_nonneg (by linarith only [h.half]) (sq_nonneg _))

theorem small {q : Base N V E} (hc : 1 ≤ C) (j : Site V E)
    (hl : level G C j q ≤ size C) :
    ‖value G j q true‖ ≤ 1 / C * scale C j :=
  (div_le_iff₀ (scale_pos hc j)).mp (hl.trans (size_le hc))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
