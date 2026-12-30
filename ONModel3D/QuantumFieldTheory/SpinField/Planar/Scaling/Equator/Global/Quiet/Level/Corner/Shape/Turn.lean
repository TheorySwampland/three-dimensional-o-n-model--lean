module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Map
import Mathlib.Tactic.Ring

/-! Rotations of the plane are spherical rotations with zero second
spin coordinate. They rotate exactly the directions of a polar graph,
including at the centre where every graph contains a neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Mix (reading reading_unit reading_mono reading_nonneg Admissible)
open Corner.Average (OrderedLayer Window GapSuper)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {M : VonNeumannAlgebra H} {η : ℝ → ℝ}

open scoped ComplexConjugate

theorem turn_direction (c : Circle) (hz : z ≠ 0) :
    direction ((c:ℂ)*z) = c * direction z := by
  apply Subtype.ext
  have he := norm_mul_direction ((c:ℂ)*z)
  rw [norm_mul,Circle.norm_coe,one_mul] at he
  apply mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz : (‖z‖:ℂ) ≠ 0)
  rw [he,Circle.coe_mul,mul_left_comm (↑‖z‖:ℂ),norm_mul_direction]

theorem turn_region (w : Zone a b) (c : Circle) (r : ℝ) (f : C(Circle, ℝ)) :
    (fun z : ℂ => (c:ℂ)*z) '' region a b r (turned c f) = region a b r f := by
  have ht (z : ℂ) : z ∈ region a b r (turned c f) ↔ (c:ℂ)*z ∈ region a b r f := by
    by_cases hz : z = 0
    · rw [hz,mul_zero]
      have he (g : C(Circle, ℝ)) : (0:ℂ) ∈ region a b r g := by
        rw [region,mem_ofPred_eq,angle_zero]
        exact w.pos.trans_le (w.clip_mem _).1
      exact iff_of_true (he _) (he _)
    have h₀ : angle ((c:ℂ)*z) = angle z := by rw [angle,angle,norm_mul,Circle.norm_coe,one_mul]
    rw [region,region,mem_ofPred_eq,mem_ofPred_eq,h₀,turn_direction c hz]
    rfl
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (ht x).mp hx
  · intro hz
    have he : (c:ℂ) * ((c:ℂ)⁻¹*z) = z := mul_inv_cancel_left₀ (Circle.coe_ne_zero c) z
    exact ⟨_,(ht _).mpr (he.symm ▸ hz),he⟩

private theorem spin_zero (a : Circle) (z : ℂ) :
    rotateSphere a 0 z = ((a*a : Circle):ℂ) * z := by
  have h : conj (a:ℂ) ≠ 0 := by simp
  rw [rotateSphere,map_zero,neg_zero,zero_mul,zero_div,zero_add,add_zero,Circle.coe_mul,
    div_eq_iff h]
  have he : (a:ℂ)*conj (a:ℂ) = 1 := by rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  calc
    _ = (a:ℂ) * z * (a*conj (a:ℂ)) := by rw [he]; ring
    _ = _ := by ring

theorem turn_value (w : Zone a b) {ξ : ℝ → H} (h : Rotations G ξ)
    (T r : ℝ) (c : Circle) (f : C(Circle, ℝ)) :
    value G (ξ T) a b r (turned c f) = value G (ξ T) a b r f := by
  let p := Circle.exp (Complex.arg c / 2)
  have he : p*p = c := by unfold p; rw [← Circle.exp_add,add_halves,Circle.exp_arg]
  obtain ⟨U,hU,hx,hu⟩ := h p 0 (by simp)
  have hi : rotateSphere p 0 '' region a b r (turned c f) = region a b r f := by
    rw [show rotateSphere p 0 = fun z => (c:ℂ)*z from funext fun z => by
      rw [spin_zero,he],turn_region w]
  have hb := w.bounded_region r f
  rw [← hi] at hb
  have hh := hu _ (w.open_region _ _) (w.bounded_region _ _) hb (by simp)
  rw [hi] at hh
  rw [value,value,← hh,reading_fixed U (hx T) hU]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
