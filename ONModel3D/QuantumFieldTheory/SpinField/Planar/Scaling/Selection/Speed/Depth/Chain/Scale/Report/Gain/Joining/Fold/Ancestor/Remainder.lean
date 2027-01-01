module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Separate the ordinary prediction from its centered numerator. The positive part always consumes one order of the input jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

variable {W : Ω → Direction} {M N : ℝ}

theorem project_unit (p : Law Ω) (b : Ω → Y) (x : Ω) :
    project univ p.mass b (fun _ => 1) x = 1 := by
  rw [project_eq]
  simp only [mul_one,← map_sum,full_mass p.positive,map_one]

def remainder (p : Law Ω) (b : Ω → Y) (W f : Ω → Direction) (x : Ω) :=
  (project univ p.mass b (fun y => (W y - 1) * f y) x -
    project univ p.mass b (fun y => W y - 1) x * project univ p.mass b f x) *
    (project univ p.mass b W x)⁻¹

theorem innovation_eq (p : Law Ω) (b : Ω → Y) (hW : ∀ x, constantCoeff (W x) = 1)
    (f : Ω → Direction) :
    conditional p.mass b W f =
      fun x => project univ p.mass b f x + remainder p b W f x := by
  funext x
  have hm := PowerSeries.mul_inv_cancel (project univ p.mass b W x)
    (by rw [project_one p.positive hW]; exact one_ne_zero)
  rw [conditional,remainder]
  simp only [sub_mul,one_mul,project_sub,project_unit]
  linear_combination (project univ p.mass b f x) * hm

theorem remainder_constant (p : Law Ω) (b : Ω → Y) (hW : ∀ x, constantCoeff (W x) = 1)
    (f : Ω → Direction) (x : Ω) : constantCoeff (remainder p b W f x) = 0 := by
  have he {g : Ω → Direction} (h : ∀ y, constantCoeff (g y) = 0) :
      constantCoeff (project univ p.mass b g x) = 0 := by
    rw [project_eq,map_sum]
    exact sum_eq_zero fun y _ => by rw [map_mul,h,mul_zero]
  have hz (y) : constantCoeff (W y - 1) = 0 := by rw [map_sub,hW,map_one,sub_self]
  rw [remainder,map_mul,map_sub,he (g := fun y => (W y - 1) * f y)
    (fun y => by rw [map_mul,hz,zero_mul]),
    map_mul,he hz,zero_mul,sub_self,zero_mul]

theorem remainder_bound (b : Ω → Y) (hr : 0 < r)
    (hW : ∀ x, constantCoeff (W x) = 1)
    (hm : BoundedJet p (k+1) (2*(2*r)) M (fun x => W x-1))
    (hn : BoundedJet p (k+1) (2*r) N (fun x => (project univ p.mass b W x)⁻¹))
    (h : BoundedJet p k (2*(2*r)) B f) :
    BoundedJet p (k+1) r (2*M*N*B) (remainder p b W f) := by
  have hz (x) : constantCoeff (W x - 1) = 0 := by rw [map_sub,hW,map_one,sub_self]
  have hz' (x) : constantCoeff (project univ p.mass b (fun y => W y - 1) x) = 0 := by
    rw [project_sub,project_unit,map_sub,project_one p.positive hW,map_one,sub_self]
  have h₁ := (hm.positive_product h hz).project_bound b
  have h₂ := (hm.project_bound b).positive_product (h.project_bound b) hz'
  exact ((h₁.minus h₂ (by positivity)).product hn).mono (le_of_eq (by ring))

theorem conditional_bound (b : Ω → Y) (hr : 0 < r)
    (hW : ∀ x, constantCoeff (W x) = 1)
    (hm : BoundedJet p (k+1) (2*(2*r)) M (fun x => W x-1))
    (hn : BoundedJet p (k+1) (2*r) N (fun x => (project univ p.mass b W x)⁻¹))
    (h : BoundedJet p k (2*(2*r)) B f) (h' : BoundedJet p (k+1) r A f) :
    BoundedJet p (k+1) r (A + 2*M*N*B) (conditional p.mass b W f) := by
  rw [innovation_eq p b hW]
  exact (h'.project_bound b).plus (remainder_bound b hr hW hm hn h) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
