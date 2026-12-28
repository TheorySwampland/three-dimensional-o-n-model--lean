module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Line

/-! Use a fixed bounded magnetic clipping as a separating coordinate for
the singlet. Only a scalar attenuation of that observation varies by row.
The coordinate map is the same at all radii, including a zero amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter MeasureTheory
open Stress.Fixed.Construction.Trim (clip_bound)
open scoped Topology

def band (e γ : ℝ) : Band ℝ e γ where
  singlet := 1
  coefficient := ContinuousLinearMap.id ℝ ℝ
  dilate := Mirror.scalar ((2:ℝ)^(-e))
  test := ContinuousLinearMap.id ℝ ℝ
  positive := zero_lt_one
  eigen := rfl
  gap := by
    intro j x
    simp only [ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, sub_self, norm_zero]
    positivity

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e a N T x : ℝ}

private theorem attenuation {y m : ℝ} (hT : 0 < T) (hy : y ≠ 0)
    (hm : |y| ≤ 16 * |m|) (F : Observable) (hf : ∀ σ, |F σ| ≤ T) (σ : SpinConfiguration 2) :
    |((y/(16*T)/m) • F : Observable) σ| ≤ 1 := by
  have hm' : 0 < |m| := by linarith only [hm,abs_pos.mpr hy]
  rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hf σ) (abs_nonneg _)).trans ?_
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 16*T),div_mul_eq_mul_div,
    div_le_iff₀ hm',one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hm hT.le).trans_eq (by ring)

private theorem coordinate_at (h : Holds L G H A r S z e a N T)
    (ha : 0 < a) (hT : 0 < T) (hA : A.Outside) (hS : Tendsto S atTop atTop)
    (j : ℕ) (hx : Tendsto (reading L G H A r S z j) atTop (𝓝 x)) :
    ∃ Y : ℕ → Observable, (∀ i σ, |Y i σ| ≤ 1) ∧
      Tendsto (fun i => pairing (L i).state (layer L G H r S z (j+4) 1 i) (Y i))
        atTop (𝓝 (x/(16*T))) := by
  by_cases hx' : x = 0
  · exact ⟨fun _ => 0, by simp, by simp [hx', pairing]⟩
  let u (i) := radius j (S i)
  let m (i) := pickup (L i) G H A (r i) (u i) (z i) T
  let F (i) := clipped T ((L i).test G A (u i))
  let Y (i) := if |x| ≤ 16 * |m i| then (x/(16*T)/m i) • F i else 0
  have hp := abs_pos.mpr hx'
  refine ⟨Y, fun i σ => ?_, tendsto_const_nhds.congr' ?_⟩
  · unfold Y
    split
    · rename_i hm
      exact attenuation hT hx' hm (F i) (fun _ => clip_bound hT.le _) σ
    simp
  filter_upwards [h j _ (by positivity : 0 < a*|x|/16),
    hx.abs.eventually_const_le (half_lt_self hp),
    (radius_large hS (j+4)).eventually_gt_atTop 0] with i hi hu hv
  have hm : |x| ≤ 16 * |m i| := by
    have hh := hi.lower
    change |x|/2 ≤ |signal (L i) G H A (r i) (u i) (z i)| at hu
    change _ ≤ 2*a * |m i| + _ at hh
    apply le_of_mul_le_mul_left _ ha
    linarith only [hh,mul_le_mul_of_nonneg_left hu ha.le,mul_pos ha hp]
  have hm' : m i ≠ 0 := abs_pos.mp (by linarith only [hm,hp])
  have hxv : radius (j+4) (S i) ≤ u i :=
    (le_mul_of_one_le_left hv.le (one_le_pow₀ one_le_two)).trans_eq (mul_radius j 4 (S i))
  have he := clipped_pair (L i) G H hA (r i) (z i) T (hv.trans_le hxv) hxv
  rw [show Y i = (x/(16*T)/m i) • F i from ite_eq_left hm, layer, one_mul]
  have hh (π : Collision.State) (U V : Observable) (b : ℝ) :
      pairing π U (b • V) = b * pairing π U V := by
    simp only [pairing, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (U _) b,
      integral_const_mul]
  rw [hh]
  exact ((congrArg (x/(16*T)/m i * ·) he).trans (div_mul_cancel₀ _ hm')).symm

theorem Holds.coordinates (h : Holds L G H A r S z e a N T)
    (ha : 0 < a) (hT : 0 < T) (hA : A.Outside) (hS : Tendsto S atTop atTop)
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 x)) (γ : ℝ) :
    Coordinates L G H r S z (band e γ) (fun j => power e j * x) := by
  let F : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
    ⟨⟨fun y _ => y/(16*T), by intros; ext; simp [add_div]⟩,
      by intros; ext; simp [mul_div_assoc]⟩
  refine ⟨fun j => ?_,1,F,?_,fun j _ => coordinate_at h ha hT hA hS j (h.inward ha hx j)⟩
  · change (2:ℝ)^(-e) * (power e (j+1) * x) = _
    rw [power_add,show power e 1 = 2^e by simp [power], Real.rpow_neg zero_lt_two.le]
    have hp : (2:ℝ)^e ≠ 0 := by positivity
    field_simp
  intro y z he
  exact (div_left_inj₀ (by positivity : (16*T) ≠ 0)).mp (congrFun he 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
