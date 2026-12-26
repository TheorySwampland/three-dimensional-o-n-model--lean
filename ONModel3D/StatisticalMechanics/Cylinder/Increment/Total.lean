module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Block

/-! The sum over horizontal displacements and the stationary layer mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

def total (N L : ℕ+) (β : ℝ) (a : ℕ →₀ ℝ) := ∑ x, read N L β x a

def mean (N L : ℕ+) : C(Layer N L, SpinSpace N) :=
  ⟨layerMean,Direction.continuous_mean⟩

theorem card_square (L : ℕ+) : (Fintype.card (Square L) : ℝ) = (L.val : ℝ)^2 := by
  simp [Square, ZMod.card]

theorem mean_traced (N L : ℕ+) (β : ℝ) (m : ℕ) :
    traced β (mean N L) m =
      ((L.val : ℝ)^2)⁻¹ * ∑ x, corr N L β x m := by
  have h : traced β (mean N L) m =
      (((L.val : ℝ)^2)⁻¹ * ((L.val : ℝ)^2)⁻¹) * traced β (block N (id : Square L → Square L)) m := by
    rw [traced_eq,traced_eq,← integral_const_mul]
    refine integral_congr_ae <| ae_of_all _ fun z => ?_
    simp only [mean,block,ContinuousMap.coe_mk,layerMean,real_inner_smul_left,
      real_inner_smul_right,mul_assoc,id_eq]
  rw [h,block_eq]
  have he (x : Square L) : (∑ y, corr N L β (id y-id x) m) = ∑ y, corr N L β y m :=
    Equiv.sum_comp (Equiv.subRight x) (fun y => corr N L β y m)
  simp only [he,Finset.sum_const, Finset.card_univ, nsmul_eq_mul,card_square]
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  field_simp

theorem total_eq (N L : ℕ+) (β : ℝ) (a : ℕ →₀ ℝ) :
    total N L β a = (L.val : ℝ)^2 * form (traced β (mean N L)) a := by
  rw [funext (mean_traced N L β), form_const_mul, form_sum, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr L.pos.ne')), one_mul]
  rfl

theorem total_diff (N L : ℕ+) (β : ℝ) (hm : 0 < m) :
    total N L β (diff m) = (L.val : ℝ)^2 * gap N L β m := by
  rw [total_eq,traced_diff β hm]
  rfl

theorem total_one (N L : ℕ+) (hβ : 0 < β) :
    total N L β (diff 1) ≤ (N.val : ℝ) / β := by
  rw [total_diff N L β Nat.one_pos]
  refine le_trans (mul_le_mul_of_nonneg_left (mean_displacement N L hβ) (sq_nonneg _)) ?_
  exact le_of_eq (mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr L.pos.ne')))

theorem total_majorize (N L : ℕ+) (hβ : 0 ≤ β) {ε : ℝ}
    (h : ∀ t, wave b t ≤ wave a t + ε * wave (diff 1) t) :
    total N L β b ≤ total N L β a + ε * total N L β (diff 1) := by
  have hp : ∀ t, 0 ≤ wave (a + ε • diff 1 - b) t := by
    intro t
    simp only [wave_eq,map_sub,map_add,map_smul,smul_eq_mul]
    exact sub_nonneg.mpr (h t)
  have he := traced_nonneg hβ hp (mean N L)
  rw [map_sub,map_add,map_smul,smul_eq_mul] at he
  rw [total_eq,total_eq,total_eq,mul_left_comm ε,← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
