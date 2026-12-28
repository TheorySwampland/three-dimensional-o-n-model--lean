module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! The eventual price at a fixed dyadic radius. Bounded radii
and bounded susceptibility quotient have a common finite price
throughout the temperature band. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Current.Twist.Row.Jump (tile_size)
open Weak (quotient)

def Feasible (β : Band) (K : ℝ) (l i : ℕ) : Prop :=
  ∀ᶠ N in atTop, Uniform (in_band β.property).1.le K N l (2^i)

variable {β : Band} {K C R : ℝ} {D l i j : ℕ}

theorem Feasible.mono (h : Feasible β K l i) (hK : K ≤ R) : Feasible β R l i :=
  Eventually.mono h fun _ hu => hu.mono hK

theorem bounded (hl : 1 ≤ l) (hD : 2^i ≤ D) :
    Feasible β (343 * X betaChi D) l i := by
  have hb := in_band β.property
  have hs : 1 ≤ 2^i := one_le_pow₀ one_le_two
  refine Eventually.of_forall fun N => (uniform_finite hb.1.le hl N _).mono ?_
  rw [Weak.level_sq hb]
  have hX := positive hb (2^i)
  have hu : X β (2^i) ≤ X betaChi D :=
    (mono hb hD).trans (Finset.sum_le_sum fun x _ => Threshold.free_twoPoint_mono hb.1.le hb.2 x)
  refine (mul_le_mul_of_nonneg_right (tile_size hs).2 (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 343))
  field_simp

theorem Feasible.compare (h : Feasible β K l i) (hK : 0 ≤ K) (hl : 4 ≤ l)
    (hD : 4 ≤ D) (hs : slidingConstant ≤ D) (hij : D*2^i ≤ 2^j)
    (hQ : quotient β (2^j) ≤ C * quotient β (2^i)) :
    Feasible β (1372*K*C) l j := by
  have hd : i+2 ≤ j := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    rw [pow_add,mul_comm]
    exact (Nat.mul_le_mul_right _ hD).trans hij
  have hx : slidingConstant * (2:ℝ)^i ≤ (2:ℝ)^j :=
    (mul_le_mul_of_nonneg_right hs (by positivity)).trans (by exact_mod_cast hij)
  exact Eventually.mono h fun _ hn => hn.compare (in_band β.property) hK hl hd hx hQ

theorem cheap (hl : 4 ≤ l) (hD : 4 ≤ D) (hs : slidingConstant ≤ D) (hR : 0 ≤ R) :
    ∃ A > (0:ℝ), ∀ β : Band, ∀ i, 2^i < D ∨ quotient β (2^i) ≤ R → Feasible β A l i := by
  have h₀ := half_pos betaChi_pos
  have h₁ := positive (show betaChi / 2 ∈ Set.Ioc 0 betaChi
    from ⟨h₀,half_le_self betaChi_pos.le⟩) 1
  have h₂ := positive (show betaChi ∈ Set.Ioc 0 betaChi from ⟨betaChi_pos,le_rfl⟩) D
  let Y := 343 * X betaChi D
  let Z := R / X (betaChi/2) 1
  have hY : 0 < Y := by unfold Y; positivity
  have hZ : 0 ≤ Z := div_nonneg hR h₁.le
  refine ⟨max Y (1372*Y*Z),hY.trans_le (le_max_left ..),fun β i h => ?_⟩
  rcases lt_or_ge (2^i) D with hi|hi
  · exact (bounded (β := β) (l := l) (by omega) hi.le).mono (le_max_left ..)
  have hx : X (betaChi/2) 1 ≤ quotient β (2^0) := by
    simp only [quotient,pow_zero,Nat.cast_one,div_one]
    exact Finset.sum_le_sum fun x _ => Threshold.free_twoPoint_mono h₀.le β.property.1 x
  have hq : quotient β (2^i) ≤ Z * quotient β (2^0) :=
    (h.resolve_left (not_lt.mpr hi)).trans
      ((div_mul_cancel₀ R h₁.ne').symm.trans_le (mul_le_mul_of_nonneg_left hx hZ))
  have hc : Feasible β Y l 0 := bounded (by omega) (by simp only [pow_zero]; omega)
  exact (hc.compare hY.le hl hD hs (by simpa using hi) hq).mono (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
