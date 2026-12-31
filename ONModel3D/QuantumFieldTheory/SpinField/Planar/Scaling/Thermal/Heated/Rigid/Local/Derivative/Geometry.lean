module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Select

/-! Take a pole one half-step of the tangent scale from the selected center. Choosing its parity makes both reflected endpoints accessible by even steps from the original point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

def shift (d : Fin 3) (v : ℤ) : Site := Pi.single d v

theorem shift_norm (d : Fin 3) (v : ℤ) : ‖shift d v‖ = |(v:ℝ)| := by
  simp [shift,Pi.norm_single,Int.norm_eq_abs]

theorem shift_add (d : Fin 3) (u v : ℤ) :
    shift d (u+v) = shift d u + shift d v := by simp [shift,Pi.single_add]

theorem shift_neg (d : Fin 3) (u : ℤ) :
    shift d (-u) = -shift d u := by simp [shift,Pi.single_neg]

theorem pole_offset (j : ℕ) (v : ℤ) :
    ∃ l : ℕ, 128*j ≤ l ∧ l ≤ 128*j+1 ∧ 2 ∣ v+(l:ℤ) := by
  by_cases h : 2 ∣ v
  · exact ⟨128*j,le_rfl,by omega,by omega⟩
  exact ⟨128*j+1,by omega,le_rfl,by omega⟩

theorem pole_step {j l : ℕ} {v : ℤ} (hj : 1 ≤ j) (hv : |v| ≤ (j:ℤ))
    (hl : 128*j ≤ l) (hu : l ≤ 128*j+1) (he : 2 ∣ v+(l:ℤ)) (d : Fin 3) (g : Flip) :
    ∃ k : ℕ, j ≤ k ∧ k ≤ 65*j ∧
      (shift d v + g.act (vector d l) = vector d (2*k) ∨
       shift d v + g.act (vector d l) = -vector d (2*k)) := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp hv
  rw [g.act_vector]
  split
  · let k := ((l:ℤ)-v).toNat / 2
    have hk : v + -(l:ℤ) = -((2*k:ℕ):ℤ) := by dsimp [k]; omega
    refine ⟨k,by omega,by omega,Or.inr ?_⟩
    change shift d v + -shift d l = -shift d (2*k : ℕ)
    rw [← shift_neg,← shift_add,hk,shift_neg]
  · let k := (v+l).toNat / 2
    have hk : v+(l:ℤ) = ((2*k:ℕ):ℤ) := by dsimp [k]; omega
    refine ⟨k,by omega,by omega,Or.inl ?_⟩
    change shift d v + shift d l = shift d (2*k : ℕ)
    rw [← shift_add,hk]

structure Region (x y : Site) (K n A : ℕ) : Prop where
  first : x ∈ box (K*n)
  last : y ∈ box (K*n)
  apart : 512*(A:ℝ) ≤ ‖y-x‖
  width : 4*A ≤ n

namespace Region

variable {A : ℕ} (h : Region x y K n A)
include h

theorem second : y ∈ box ((K+1)*n) := Cut.box_subset (by rw [add_mul]; omega) h.last

theorem shifted {w : Site} (hw : ‖w‖ ≤ 3*(A:ℝ)) :
    x+w ∈ box ((K+1)*n) ∧ 256*(A:ℝ) ≤ ‖y-(x+w)‖ := by
  constructor
  · apply mem_box_norm.mpr
    refine (norm_add_le _ _).trans ((add_le_add (mem_box_norm.mp h.first) hw).trans ?_)
    have h₀ := h.width
    rw [add_mul,one_mul,Nat.cast_add]
    gcongr
    exact_mod_cast (show 3*A ≤ n by omega)
  · have ht : ‖y-x‖ ≤ ‖y-(x+w)‖+‖w‖ := by
      simpa only [show y-(x+w)+w = y-x by abel] using norm_add_le (y-(x+w)) w
    linarith only [ht,h.apart,hw,Nat.cast_nonneg (α := ℝ) A]

theorem centre {v : ℤ} (d : Fin 3) (hv : |v| ≤ (A:ℤ)) :
    x+shift d v ∈ box ((K+1)*n) ∧ 256*(A:ℝ) ≤ ‖y-(x+shift d v)‖ := by
  apply h.shifted
  rw [shift_norm,← Int.cast_abs]
  exact_mod_cast (show |v| ≤ 3*(A:ℤ) by omega)

theorem endpoint (d : Fin 3) {j : ℕ} (hj : j ≤ A) :
    x+vector d (2*j) ∈ box ((K+1)*n) := by
  refine (h.shifted ?_).1
  rw [vector_norm]
  exact_mod_cast (show 2*j ≤ 3*A by omega)

theorem start : x ∈ box ((K+1)*n) := Cut.box_subset (by rw [add_mul]; omega) h.first

end Region
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
