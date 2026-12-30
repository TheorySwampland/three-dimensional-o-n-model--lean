module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Plane.Corner
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two corners with opposite orientation in time add up to twice the slab
reading, moved to the position of the cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (edge)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t : Fin 3}

/-- The other orientation in time. -/
@[expose] def toggle (t : Fin 3) (e : Fin 3 → Bool) : Fin 3 → Bool := Function.update e t (!e t)

theorem toggle_toggle (t : Fin 3) (e : Fin 3 → Bool) : toggle t (toggle t e) = e := by
  simp [toggle]

/-- Lateral position of the cell for a given orientation. -/
@[expose] def aside (t : Fin 3) (s : ℕ) (e : Fin 3 → Bool) (l : Site) : Site :=
  site t 0 (if e (t+1) then l (t+1) else l (t+1)-s) (if e (t+2) then l (t+2) else l (t+2)-s)

private theorem apart_axes (t : Fin 3) : t+1 ≠ t ∧ t+2 ≠ t := by revert t; decide

private theorem turned (hν : IsFreeBoundaryState betaChi ν) (hs : 2 ≤ s) (l : ℤ) :
    (second (volume t s l (l+2*s)) - second (volume t s (l+s) (l+2*s))) + (second (volume t s (l-s) (l+s)) - second (volume t s (l-s) l)) =
      (2:ℝ) • (cap ν t s s).comp (Slab.move (along t l)) - second (link ν t s l (l+s) (l+2*s)) - second (link ν t s (l-s) l (l+s)) := by
  have h₁ (u v : Bool) : volume t s l (l+2*s) u v = volume t s l (l+s) u v + volume t s (l+s) (l+2*s) u v + plate ν t s (l+s) u v -
      link ν t s l (l+s) (l+2*s) u v := by
    rw [add_sub_assoc,← room_cut hν (by omega) (by omega) u v]
    abel
  have h₂ (u v : Bool) : volume t s (l-s) (l+s) u v = volume t s (l-s) l u v + volume t s l (l+s) u v + plate ν t s l u v -
      link ν t s (l-s) l (l+s) u v := by
    rw [add_sub_assoc,← room_cut hν (by omega) (by omega) u v]
    abel
  have h₃ (u v : Bool) : (volume t s 0 s u v).comp (Slab.move (along t l)) = volume t s l (l+s) u v := by
    rw [volume_move,zero_add,add_comm (s:ℤ) l]
  have h₄ (u v : Bool) : (plate ν t s 0 u v).comp (Slab.move (along t l)) = plate ν t s l u v := by rw [plate_move hν,zero_add]
  have h₅ (u v : Bool) : (plate ν t s s u v).comp (Slab.move (along t l)) = plate ν t s (l+s) u v := by
    rw [plate_move hν,add_comm (s:ℤ) l]
  simp only [cap,ContinuousMap.add_comp,ContinuousMap.smul_comp,second_comp,h₃,h₄,h₅]
  simp only [second,h₁,h₂]
  module

theorem pair_small (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (t : Fin 3) (e : Fin 3 → Bool) (l : Site),
    |l t| ≤ 6*s → Small ν t s C (cornerMap s e l + cornerMap s (toggle t e) l -
      (2:ℝ) • ((cap ν t s s).comp (Slab.move (along t (l t)))).comp (Slab.move (aside t s e l))) := by
  obtain ⟨C,hC,h⟩ := link_small hν 8
  refine ⟨8+8+(C+C),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with s hs hs₁ t e l hl
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  let w := aside t s e l
  let T (b : Bool) := second (volume t s (edge s b false (l t)).1 (edge s b false (l t)).2) -
    second (volume t s (edge s b true (l t)).1 (edge s b true (l t)).2)
  have p₁ : Small ν t s 8 (cornerMap s e l - (T (e t)).comp (Slab.move w)) := corner_small hν (by omega) t e l
  have p₂ : Small ν t s 8 (cornerMap s (toggle t e) l - (T (!e t)).comp (Slab.move w)) := by
    have := corner_small hν (show 1 ≤ s by omega) t (toggle t e) l
    simp only [toggle,Function.update_self,Function.update_of_ne (apart_axes t).1,Function.update_of_ne (apart_axes t).2] at this
    exact this
  have p₃ := (hs t (l t) (l t+2*s) (l t+s) (by omega) (by omega) (by omega) (by omega)).comp_move hν w
  have p₄ := (hs t (l t-s) (l t+s) (l t) (by omega) (by omega) (by omega) (by omega)).comp_move hν w
  have key : T (e t) + T (!e t) = (2:ℝ) • (cap ν t s s).comp (Slab.move (along t (l t))) - second (link ν t s (l t) (l t+s) (l t+2*s)) -
      second (link ν t s (l t-s) (l t) (l t+s)) := by
    rw [← turned hν hs₁]
    have h₁ : T true = second (volume t s (l t) (l t+2*s)) - second (volume t s (l t+s) (l t+2*s)) := by
      simp only [T,edge,ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero]
    have h₂ : T false = second (volume t s (l t-s) (l t+s)) - second (volume t s (l t-s) (l t)) := by
      simp only [T,edge,ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,sub_zero,add_sub_cancel_right]
    cases e t
    · rw [Bool.not_false,h₁,h₂,add_comm]
    · rw [Bool.not_true,h₁,h₂]
  refine Eq.mp (congrArg (Small ν t s _) ?_) ((p₁.add p₂).sub (p₃.add p₄))
  have k := congrArg (fun Y : C(Ω,ℝ) => Y.comp (Slab.move w)) key
  simp only [ContinuousMap.add_comp,ContinuousMap.sub_comp,ContinuousMap.smul_comp] at k
  have k' := eq_sub_of_add_eq k
  rw [k']
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
