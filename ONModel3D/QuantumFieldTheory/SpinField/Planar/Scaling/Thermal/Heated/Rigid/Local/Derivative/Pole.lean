module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Witness

/-! The two reflected legs stay separated from the bond and the far spin. The same placement estimate therefore applies to every term of the projection. -/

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

open Insertion (centered)
open Sequence (Window)

namespace Derivative.Record

variable {d : Fin 3} {H c D : ℝ} (a : Record s d K C H δ c D)

theorem near : a.centre ∈ box ((K+1)*s.n a.i) ∧ 256*(a.A:ℝ) ≤ ‖a.y-a.centre‖ :=
  a.setup.region.centre d (a.selected.offset.trans (by exact_mod_cast a.selected.last))

theorem far (hr : 65*a.j ≤ a.A) (g : Flip) :
    a.centre+g.act a.pole ∈ box ((K+1)*s.n a.i) ∧
    256*(a.A:ℝ) ≤ ‖a.y-(a.centre+g.act a.pole)‖ := by
  rw [centre,add_assoc]
  apply a.setup.region.shifted
  apply (norm_add_le ..).trans
  rw [shift_norm,← Int.cast_abs,Flip.norm_act,pole,vector_norm]
  have hv := a.selected.offset
  have hh := a.upper
  have hj := a.radius
  exact_mod_cast (show |a.v| + (a.len:ℤ) ≤ 3*(a.A:ℤ) by omega)

theorem bond (g : Flip) :
    foot a.centre g ∈ box ((K+1)*s.n a.i) ∧
    256*(a.A:ℝ) ≤ ‖a.y-foot a.centre g‖ := by
  have hs : a.x+(foot a.centre g-a.x) = foot a.centre g := by abel
  rw [← hs]
  apply a.setup.region.shifted
  have ht := norm_sub_le_norm_sub_add_norm_sub (foot a.centre g) a.centre a.x
  apply ht.trans
  have hh : ‖a.centre-a.x‖ ≤ (a.A:ℝ) := by
    rw [centre,add_sub_cancel_left,shift_norm,← Int.cast_abs]
    exact_mod_cast a.selected.offset.trans (show (a.j:ℤ) ≤ a.A by exact_mod_cast a.selected.last)
  have he : 2 ≤ (a.A:ℝ) := by exact_mod_cast a.setup.window.first
  linarith only [foot_distance a.centre g,hh,he]

theorem gap (g : Flip) : (a.j:ℝ) ≤ ‖a.centre+g.act a.pole-foot a.centre g‖ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (a.centre+g.act a.pole) (foot a.centre g) a.centre
  rw [add_sub_cancel_left,Flip.norm_act,pole,vector_norm] at ht
  have hj : 2 ≤ (a.j:ℝ) := by exact_mod_cast a.radius
  have h₀ : 128*(a.j:ℝ) ≤ a.len := by exact_mod_cast a.lower
  unfold pole
  linarith only [ht,foot_distance a.centre g,hj,h₀]

theorem agree (hr : 65*a.j ≤ a.A) : (a.plain-a.correction) (probe a.pole) = 0 :=
  adjust_probe a.setup.window d _ (fun g => (a.far hr g).1) a.setup.region.second

theorem placement (hr : 65*a.j ≤ a.A) {t : ℝ}
    (ht : t*s.n a.i ≤ a.j) (hm : Placement s a.i (K+1) t) :
    |(a.plain-a.correction) (probe a.pole * centered (s.law a.i) 0)| ≤
      8*((t^2*Unit.p ν (s.n a.i))*C*s.L a.i^2) := by
  have hu : t*s.n a.i ≤ 256*(a.A:ℝ) :=
    ht.trans (by exact_mod_cast (show a.j ≤ 256*a.A by omega))
  refine adjust_mark a.setup.window d _ (fun g => (a.far hr g).1) a.setup.region.second
    (mul_nonneg (sq_nonneg t) (Unit.p_nonneg _ _)) fun g => ?_
  have h := a.far hr g
  have h' := a.bond g
  exact (hm _ h.1 _ a.setup.region.second _ h'.1
    (by rw [norm_sub_rev]; exact hu.trans h.2) (ht.trans (a.gap g))
      (hu.trans h'.2)).trans_eq (by ring)

end Derivative.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
