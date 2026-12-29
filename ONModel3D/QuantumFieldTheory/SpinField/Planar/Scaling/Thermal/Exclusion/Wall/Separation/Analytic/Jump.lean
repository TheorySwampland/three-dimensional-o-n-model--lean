module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-! A coarse displacement is a path of unit increments. Telescope
every coordinate of every difference inside the same mirror. This
allows a fixed physical displacement before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Shell.Slide (bounded_delta bounded_shift)
open Stress.Fixed.Construction.Displacement (InBox differences step step_mem add_mem origin_mem
  path_le)
open QFTInfra.LatticeMaximalCorrelation (incr shift_zero shift_shift shift_sub shift_incr)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading
open NonGaussian.Threshold (free_at_chi)

def jumps : List Site → Observable → Observable
  | [], X => X
  | u::I, X => incr u (jumps I X)

variable {X : Observable} {a r w h n : ℕ} {I : List Site} {B : ℝ}

theorem jumps_bounded (hX : IsBoundedObservable X) (I : List Site) :
    IsBoundedObservable (jumps I X) := by
  induction I with
  | nil => exact hX
  | cons u I ih => exact bounded_delta ih _

theorem jumps_inside (hX : InBox (freeState betaChi) a X) (hi : ∀ u ∈ I, u ∈ box w) :
    InBox (freeState betaChi) (a+I.length*w) (jumps I X) := by
  induction I with
  | nil => simpa [jumps] using hX
  | cons u I ih =>
    have h₁ := ih fun v hv => hi v (List.mem_cons_of_mem _ hv)
    rw [jumps,List.length_cons,Nat.add_mul,one_mul,← add_assoc]
    exact (h₁.move free_at_chi (hi u List.mem_cons_self)).sub (h₁.enlarge (by omega))

theorem jumps_commute (u : Site) (I : List Site) (X : Observable) :
    incr u (jumps I X) = jumps I (incr u X) := by
  induction I with
  | nil => rfl
  | cons v I ih =>
    rw [jumps,jumps,← ih]
    simp only [incr,shift_sub,shift_shift,add_comm u v]
    abel

theorem jumps_path (hX : InBox (freeState betaChi) a X) (hi : ∀ u ∈ I, u ∈ box w)
    (hh : a+n+r ≤ h) (hb : 0 ≤ B)
    (hc : ∀ J : List (Fin 3), J.length = n → ∀ z ∈ box r,
      mirror (freeState betaChi) (moveReading z (differences J X)) h ≤ B)
    {z : Site} {l : ℕ} (hz : z ∈ box l) (hl : l+I.length*w ≤ r)
    (J : List (Fin 3)) (hj : I.length + J.length = n) :
    mirror (freeState betaChi) (moveReading z (jumps I (differences J X))) h ≤
      (3*(w:ℝ))^I.length * B := by
  induction I generalizing z l J with
  | nil =>
    simp only [List.length_nil,zero_add,zero_mul,add_zero] at hj hl
    rw [jumps,List.length_nil,pow_zero,one_mul]
    exact hc J hj z (Critical.Cut.box_subset hl hz)
  | cons u I ih =>
    have hp := hi u List.mem_cons_self
    have hI : ∀ v ∈ I, v ∈ box w := fun v hv => hi v (List.mem_cons_of_mem _ hv)
    rw [List.length_cons] at hj hl
    rw [Nat.add_mul,one_mul] at hl
    let F := fun v => moveReading (z+v) (jumps I (differences J X))
    have hf : ∀ v ∈ box w, InBox (freeState betaChi) h (F v) := by
      intro v hv
      exact ((jumps_inside (hX.differences free_at_chi J) hI).move free_at_chi
        (add_mem hz hv)).enlarge (by omega)
    have hd (v : Site) (hv : v ∈ box w) (k : Fin 3) (_ : v + step k ∈ box w) :
        mirror (freeState betaChi) (F (v+step k) - F v) h ≤ (3*(w:ℝ))^I.length * B := by
      have ht := ih hI (add_mem hz hv) (by omega) (k::J) (by simp only [List.length_cons]; omega)
      rw [differences,← jumps_commute,incr,shift_sub,shift_shift,add_assoc] at ht
      exact ht
    have he := path_le free_at_chi hf (by positivity) hd hp
    simp only [F,add_zero] at he
    rw [jumps,incr,shift_sub,shift_shift,List.length_cons,pow_succ',mul_assoc]
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
