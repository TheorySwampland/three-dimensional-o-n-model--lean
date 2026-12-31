module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Mirror
import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The great-circle reflection interchanging the old pivot and
the new one preserves the given half plane. Its pole lies on the
boundary, outside all three open sets used by the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ComplexConjugate

def pole (p : ℝ) := (-4:ℝ)/p
def reach (p : ℝ) := √(4+(pole p)^2)
def swap (p : ℝ) := Corner.circle (pole p : ℂ) (reach p)

variable {p : ℝ} {z : ℂ} {R Y : Set ℂ}

theorem reach_pos (p : ℝ) : 0 < reach p := sqrt_pos.mpr (by positivity)

theorem reach_sq (p : ℝ) : (reach p)^2 = 4+(pole p)^2 := sq_sqrt (by positivity)

theorem swap_twice (p : ℝ) (z : ℂ) : swap p (swap p z) = z :=
  Disk.circle_twice _ (reach_pos p) z

theorem swap_inj (p : ℝ) : Function.Injective (swap p) :=
  Function.Involutive.injective (swap_twice p)

theorem swap_pole (p : ℝ) : swap p (pole p : ℂ) = (pole p : ℂ) := by
  rw [swap,Corner.circle,sub_self,Corner.flip_zero,smul_zero,add_zero]

theorem swap_open (p : ℝ) (ho : IsOpen R) (hn : (pole p : ℂ) ∉ R) :
    IsOpen (swap p '' R) := Disk.Rotation.circle_open ho hn (reach_pos p)

theorem swap_im (p : ℝ) (z : ℂ) :
    (swap p z).im = ((4+(pole p)^2)/‖z-(pole p:ℂ)‖^2)*z.im := by
  rw [swap,Corner.circle,Corner.flip_eq,reach_sq,Complex.add_im,Complex.ofReal_im,
    zero_add,smul_smul,Complex.smul_im,Complex.sub_im,Complex.ofReal_im,sub_zero,
    smul_eq_mul,div_eq_mul_inv]

theorem swap_bottom (p : ℝ) (z : ℂ) : swap p z ∈ bottom ↔ z ∈ bottom := by
  by_cases hz : z = (pole p : ℂ)
  · rw [hz,swap_pole]
  have hp : 0 < (4+(pole p)^2)/‖z-(pole p:ℂ)‖^2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
  change (swap p z).im < 0 ↔ z.im < 0
  rw [swap_im]
  constructor
  · exact fun h => neg_of_mul_neg_right h hp.le
  exact mul_neg_of_pos_of_neg hp

theorem pole_out (p : ℝ) : (pole p : ℂ) ∉ bottom := by simp [bottom]

theorem swap_full (p : ℝ) (h : bottom \ closure Y ⊆ R) :
    bottom \ closure (swap p '' Y) ⊆ swap p '' R := by
  intro z hz
  refine ⟨swap p z,h ⟨(swap_bottom _ _).mpr hz.1,?_⟩,swap_twice _ _⟩
  intro hh
  have hj : z ∈ (closure (swap p '' Y))ᶜ := hz.2
  have hm : z ∈ bottom ∩ (closure (swap p '' Y))ᶜ := ⟨hz.1,hj⟩
  obtain ⟨x,⟨y,hy,hx⟩,hY⟩ := _root_.mem_closure_iff.mp hh _
    (swap_open p (bottom_open.inter isClosed_closure.isOpen_compl)
      (fun h => pole_out p h.1)) (mem_image_of_mem _ hm)
  have hi : swap p x = y := by rw [← hx,swap_twice]
  exact hy.2 (subset_closure ⟨x,hY,hi⟩)

theorem swap_formula (hp : 0 < p) (hz : z ≠ (pole p:ℂ)) :
    swap p z * (1+(p:ℂ)*conj z/4) = (p:ℂ)-conj z := by
  have he : conj z - (pole p:ℂ) ≠ 0 := by
    rw [← Complex.conj_ofReal (pole p),← map_sub]
    exact fun h => sub_ne_zero.mpr hz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have h₀ : (pole p:ℂ) * (p:ℂ) = -4 := by
    rw [← Complex.ofReal_mul,pole,div_mul_cancel₀ _ hp.ne']
    norm_num
  have hd : 1+(p:ℂ)*conj z/4 = (conj z-(pole p:ℂ))*((p:ℂ)/4) := by
    linear_combination h₀/4
  rw [swap,Corner.circle,Complex.real_smul,reach_sq,Corner.flip,map_sub,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_pow,hd,← mul_assoc,add_mul,
    mul_assoc (_+_:ℂ) _ (conj z-(pole p:ℂ)),inv_mul_cancel₀ he,mul_one]
  push_cast
  linear_combination (conj z/4)*h₀

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {L : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem swap_charge (h : Disk.Great G ξ) (v : Vacuum (ξ T)) (p : ℝ)
    (hl : IsOpen L) (hr : IsOpen R) (hy : IsOpen Y)
    (hi : L ⊆ R) (hd : R ⊆ bottom) (hn : (pole p:ℂ) ∉ Y) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) =
      chargeAt (ξ T) (𝓜 (swap p '' L)) (𝓜 (swap p '' R)) (𝓜 (swap p '' Y)) := by
  have he : (reach p)^2 = 4 + ‖(pole p:ℂ)‖^2 := by
    rw [reach_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  obtain ⟨u,_,hx,hU⟩ := h _ (reach_pos p) he
  rw [← chargeAt_fixed u v.unit (hx T) (𝓜 L) (𝓜 R) (𝓜 Y),hU L hl (fun h => pole_out p (hd (hi h))),
    hU R hr (fun h => pole_out p (hd h)),hU Y hy hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
