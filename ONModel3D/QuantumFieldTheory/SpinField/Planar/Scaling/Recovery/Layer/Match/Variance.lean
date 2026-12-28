module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper moments and lower wired response in the same magnetic
scale. Signed weights are permitted for the upper moment alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (axial axial_antitone)
open Stress.Fixed.Construction.Signal (variance)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {l d : ℕ} {α C K a : ℝ} {w : Site → ℝ}

theorem origin (S : Finset Site) : move 0 S = S := by
  ext x
  simpa only [zero_add] using mem_move (Λ := S) 0 x

theorem variance_bound (a : Growth ν α C) (hl : 1 ≤ l) (hK : 0 ≤ K)
    (hw : ∀ i ∈ box l, |w i| ≤ K / ((box l).card * leg ν l)) :
    variance ν (box l) w ≤ C * K^2 := by
  have hL := leg_pos a.free l
  have hc := a.constant_pos
  have hb : (2*(l:ℝ))^3 ≤ (box l).card := by
    rw [box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn : 0 < ((box l).card:ℝ) :=
    lt_of_lt_of_le (by have : 0 < (l:ℝ) := Nat.cast_pos.mpr hl; positivity) hb
  have hd : ∀ x ∈ box l, x - (0:Site) ∈ box l := fun x hx => by simpa
  have hu : boxSum ν (2*l) ≤ C * ((box l).card * leg ν l ^ 2) := by
    refine (a.volume (show 1 ≤ 2*l by omega)).2.trans ?_
    rw [leg_sq a.free,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb (axial_antitone a.free (by omega))
      (NonGaussian.Threshold.axial_nonneg a.free _) hn.le) hc.le
  refine (Stress.Fixed.Construction.Signal.variance_le_card a.free
    (Stress.Fixed.Construction.Signal.translated_sub_mem hd) (by positivity) hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hn.le).trans_eq ?_
  field_simp

structure Profile (ν : State) (l : ℕ) (a K : ℝ) (w : Site → ℝ) : Prop where
  pos : 0 < a
  nonneg : 0 ≤ K
  weights : ∀ i ∈ box l, 0 ≤ w i
  mass : a / leg ν l ≤ ∑ i ∈ box l, w i
  cap : ∀ i ∈ box l, |w i| ≤ K / ((box l).card * leg ν l)

namespace Profile

variable (h : Profile ν l a K w) (g : Growth ν α C)
include h g

theorem lower (hl : 1 ≤ l) (hd : l ≤ d) :
    a / (64*C) * (leg ν d / leg ν l) ≤
      response betaChi (box d) (magnetic (box l) w) := by
  have hp : box l ⊆ move 0 (box d) := by rw [origin]; exact Critical.Cut.box_subset hd
  simpa only [origin] using magnetic_lower g (hl.trans hd) hp h.weights h.pos.le h.mass

theorem variance_le (hl : 1 ≤ l) : variance ν (box l) w ≤ C * K^2 :=
  variance_bound g hl h.nonneg h.cap

theorem second (hl : 1 ≤ l) (j : Fin 2) :
    (∫ σ, magnetic (box l) w j σ ^ 2 ∂ν.toMeasure) ≤ C * K^2 := by
  have he : magnetic (box l) w j = Stress.Fixed.Construction.Signal.field (box l) w j :=
    funext (magnetic_apply (box l) w j)
  rw [he]
  refine (Stress.Fixed.Construction.Signal.integral_even_le g.free _ _ _ 1).trans ?_
  simpa using h.variance_le g hl

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
