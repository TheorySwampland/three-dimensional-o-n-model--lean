module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Move

/-! Choose the forward box using only the old differential. Its
translation is five parent lengths along a signed coordinate axis.
The protected neighborhood is slightly wider than the box itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Wave Budget

structure Axis where
  index : Fin 3
  negative : Bool

def Axis.unit (e : Axis) : Space :=
  if e.negative then -Normal.axis e.index else Normal.axis e.index

def Axis.shift (e : Axis) (v : ℕ) : Site :=
  Pi.single e.index (if e.negative then -(5*(2:ℤ)^v) else 5*(2:ℤ)^v)

theorem Axis.norm (e : Axis) : ‖e.unit‖ = 1 := by
  unfold unit
  split <;> simp [Normal.axis_norm]

theorem point_add (x y : Site) : point (x+y) = point x + point y := by
  ext i
  simp [point]

theorem Axis.point_shift (e : Axis) (v : ℕ) :
    point (e.shift v) = (5*(2:ℝ)^v) • e.unit := by
  ext i
  by_cases h : i = e.index
  · subst i
    cases he : e.negative <;> simp [point,shift,unit,Normal.axis,he]
  · cases he : e.negative <;> simp [point,shift,unit,Normal.axis,he,h]

theorem select_axis (D : Normal.Form) : ∃ e : Axis, ‖D‖/2 ≤ D e.unit := by
  have hh : ∃ i : Fin 3, ‖D‖/2 ≤ |D (Normal.axis i)| := by
    by_contra! h
    have hp : 0 < ‖D‖ := by linarith only [h 0,abs_nonneg (D (Normal.axis 0))]
    have h₁ : ‖Normal.vector D‖^2 ≤ ∑ _ : Fin 3, (‖D‖/2)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ => by
        simpa only [Normal.coord_eq,sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
    rw [Normal.norm_vector,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at h₁
    linarith only [h₁,sq_pos_of_pos hp]
  obtain ⟨i,hi⟩ := hh
  rcases le_total 0 (D (Normal.axis i)) with h|h
  · rw [abs_of_nonneg h] at hi
    exact ⟨⟨i,false⟩,hi⟩
  · rw [abs_of_nonpos h] at hi
    exact ⟨⟨i,true⟩,by simpa [Axis.unit] using hi⟩

def ahead (e : Axis) (v : ℕ) (b : Site) (y : Site) : Prop :=
  Inside (center v b + point (e.shift v)) (9/16 * (2:ℝ)^v) (point y)

variable {b y : Site} {u v : ℕ} {e : Axis}

theorem shifted_ahead (h : tile v y = tile v b) :
    ahead e v b (y+e.shift v) := by
  intro i
  rw [point_add,PiLp.add_apply,PiLp.add_apply,add_sub_add_right_eq_sub,← center_congr h]
  exact (inside_cell v y i).trans (by linarith only [show 0 < (2:ℝ)^v by positivity])

theorem ahead.parent (hy : ahead e v b y) : enlarged 8 v b y := by
  have h₁ : Inside (center v b) (5*(2:ℝ)^v) (center v b + point (e.shift v)) := by
    intro i
    rw [PiLp.add_apply,add_sub_cancel_left]
    exact (abs_coord_le _ _).trans (by
      rw [Axis.point_shift,norm_smul,e.norm,mul_one,Real.norm_of_nonneg (by positivity)])
  exact (h₁.trans hy).mono (by linarith only [show 0 < (2:ℝ)^v by positivity])

theorem child_near (h : u ≤ v) (b : Site) :
    ‖center u b-center v b‖ ≤ (2:ℝ)^v := by
  have hin : Inside (center v b) ((2:ℝ)^v/2) (center u b) := by
    intro i
    have hparent := tile_iff.mp (tile_parent h b) i
    have hpow : (2:ℝ)^(v-u) * 2^u = 2^v := by rw [← pow_add,Nat.sub_add_cancel h]
    have hlo : (tile v b i:ℝ) * 2^(v-u) ≤ tile u b i := by exact_mod_cast hparent.1
    have hup : (tile u b i:ℝ) + 1 ≤ (tile v b i:ℝ)*2^(v-u) + 2^(v-u) := by
      exact_mod_cast (show tile u b i + 1 ≤ tile v b i * 2^(v-u)+2^(v-u) from hparent.2)
    have h₀ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ (2:ℝ)^u by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hup (show 0 ≤ (2:ℝ)^u by positivity)
    change |((tile u b i:ℝ)+1/2)*2^u - ((tile v b i:ℝ)+1/2)*2^v| ≤ _
    rw [mul_assoc,hpow] at h₀
    rw [add_mul _ ((2:ℝ)^(v-u)),mul_assoc,hpow] at h₁
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁,show 0 < (2:ℝ)^u by positivity]
  exact hin.norm_sub.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
