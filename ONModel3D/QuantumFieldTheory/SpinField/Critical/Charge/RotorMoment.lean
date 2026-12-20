module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MarkedLimit

/-! Real and imaginary planar components give the same two-point integral
by a simultaneous quarter turn. All moments in this file are unnormalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

def planeX (z : Rotor) := (complexSpin z).re
def planeY (z : Rotor) := (complexSpin z).im
def bitZero (z : Rotor) : ℝ := 1 - z.1.val
def bitOne (z : Rotor) : ℝ := z.1.val

@[fun_prop] theorem continuous_planeX : Continuous planeX :=
  Complex.continuous_re.comp continuous_complexSpin

@[fun_prop] theorem continuous_planeY : Continuous planeY :=
  Complex.continuous_im.comp continuous_complexSpin

@[fun_prop] theorem continuous_bitZero : Continuous bitZero := by unfold bitZero; fun_prop
@[fun_prop] theorem continuous_bitOne : Continuous bitOne := by unfold bitOne; fun_prop

theorem bitZero_bitOne (z : Rotor) : bitZero z + bitOne z = 1 := sub_add_cancel _ _
theorem bitZero_sub_bitOne (z : Rotor) : bitZero z - bitOne z = axis z := by
  unfold bitZero bitOne axis
  ring

def crossEntry (u v : Rotor) : ℝ := (planeX u * planeX v + planeY u * planeY v) / 4

namespace EasyPlane

variable {V E : Type} [Fintype V] [Fintype E] (G : EasyPlane V E) (w : V → Profile)

def raw (F : (V → Rotor) → ℝ) : ℝ := ∫ ω, F ω * G.weight ω ∂productLaw w

theorem raw_integrable {F : (V → Rotor) → ℝ} (hF : Continuous F) :
    Integrable (fun ω => F ω * G.weight ω) (productLaw w) :=
  (hF.mul G.continuous_weight).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem raw_add {F H : (V → Rotor) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    G.raw w (fun ω => F ω + H ω) = G.raw w F + G.raw w H := by
  simp only [raw,add_mul]
  exact integral_add (G.raw_integrable w hF) (G.raw_integrable w hH)

theorem raw_sub {F H : (V → Rotor) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    G.raw w (fun ω => F ω - H ω) = G.raw w F - G.raw w H := by
  simp only [raw,sub_mul]
  exact integral_sub (G.raw_integrable w hF) (G.raw_integrable w hH)

theorem raw_scale (a : ℝ) (F : (V → Rotor) → ℝ) :
    G.raw w (fun ω => a * F ω) = a * G.raw w F := by
  simp only [raw,mul_assoc,integral_const_mul]

theorem raw_const (a : ℝ) :
    G.raw w (fun _ => a) = a * (∫ ω, G.weight ω ∂productLaw w) :=
  integral_const_mul _ _

theorem raw_turn {F : (V → Rotor) → ℝ} (hF : Continuous F) (a : Circle) :
    G.raw w F = G.raw w (fun ω => F (turnAll a ω)) := by
  have hm := turnAll_preserving w a
  unfold raw
  conv_lhs =>
    rw [← hm.map_eq,integral_map (f := fun ω => F ω * G.weight ω) hm.measurable.aemeasurable
      ((hF.mul G.continuous_weight).aestronglyMeasurable)]
  simp only [weight_turn]

theorem raw_planar (i j : V) :
    G.raw w (fun ω => planeX (ω i) * planeX (ω j)) =
      G.raw w (fun ω => planeY (ω i) * planeY (ω j)) := by
  let a : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have h : Continuous (fun ω : V → Rotor => planeX (ω i) * planeX (ω j)) := by fun_prop
  rw [G.raw_turn w h a]
  simp only [planeX,planeY,turnAll,complexSpin_spinTurn,show a.val = Complex.I from rfl,
    Complex.I_mul_re,neg_mul_neg]

theorem raw_cross (i j : V) :
    G.raw w (fun ω => crossEntry (ω i) (ω j)) =
      G.raw w (fun ω => planeX (ω i) * planeX (ω j)) / 2 := by
  have hx : Continuous (fun ω : V → Rotor => planeX (ω i) * planeX (ω j)) := by fun_prop
  have hy : Continuous (fun ω : V → Rotor => planeY (ω i) * planeY (ω j)) := by fun_prop
  have he (x : ℝ) : x / 4 = (4:ℝ)⁻¹ * x := by ring
  simp only [crossEntry,he]
  rw [raw_scale,raw_add _ _ hx hy,← raw_planar]
  ring

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
