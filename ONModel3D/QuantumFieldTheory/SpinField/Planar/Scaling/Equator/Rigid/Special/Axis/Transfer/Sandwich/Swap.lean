module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Order
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases

/-! Cubic lattice symmetry preserves the full magnetic kernel under the plane chart swap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Magnetic (kernel)
open NonGaussian.Harmonic.Spectrum (place place_time)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open Stress (position)
open scoped Topology

private theorem spinMoment_coordPerm {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hc : HasCubicSymmetry ν) (π : Equiv.Perm (Fin 3)) {k : ℕ}
    (l : Fin k → Fin 2) (x : Fin k → Site) :
    spinMoment ν l (fun j => signedPermutation π (fun _ => 1) (x j)) = spinMoment ν l x := by
  have hm := hc π (fun _ => 1) (fun _ => Or.inl rfl)
  have he := integral_map hm.aemeasurable (continuous_spinProduct l x).aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm

/-- Every coordinate permutation preserves the words, even for repeated insertion sites. -/
theorem kernel_coordPerm {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (π : Equiv.Perm (Fin 3))
    {k : ℕ} (l : Fin k → Fin 2) (x : Config 2 k) :
    kernel Q k l (fun j i => x j (π i)) = kernel Q k l x := by
  classical
  let y : Config 2 k := fun j i => x j (π i)
  have hy : Function.Injective y ↔ Function.Injective x := by
    constructor
    · intro h i j he
      exact h (congrArg (fun f : Point 2 => fun a => f (π a)) he)
    · intro h i j he
      apply h
      funext a
      simpa only [y,π.apply_symm_apply] using congrFun he (π.symm a)
  change kernel Q k l y = kernel Q k l x
  by_cases hi : Function.Injective x
  · obtain ⟨a,ha,hl⟩ := hQ
    let v (m : ℕ) : Fin k → Site := Collision.cell (a m) ∘ x
    let w (m : ℕ) : Fin k → Site := fun j => signedPermutation π (fun _ => 1) (v m j)
    have hv : Tendsto (fun m => position (a m) ∘ v m) atTop (𝓝 x) :=
      Magnetic.rounded_limit ha tendsto_const_nhds
    have hw : Tendsto (fun m => position (a m) ∘ w m) atTop (𝓝 y) := by
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
      simpa only [Function.comp_apply,position,w,signedPermutation,one_mul,y] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv j) (π i)
    refine tendsto_nhds_unique_of_eventuallyEq
      (Magnetic.tendsto hν hS hp ha hl l (hy.mpr hi) hw)
      (Magnetic.tendsto hν hS hp ha hl l hi hv) (.of_forall fun m => ?_)
    exact congrArg ((probeUnit ν S p (a m)).val^k * ·)
      (spinMoment_coordPerm (Threshold.reflected hν).1.cubic π l (v m))
  · simp only [kernel,hi,hy.not.mpr hi,ite_false]

/-- Exchange the two spatial coordinates while retaining the time coordinate. -/
noncomputable def eventSwap (x : Point 2) : Point 2 :=
  Reading.event.symm ((Reading.event x).1,swap (Reading.event x).2)

theorem eventSwap_coord (x : Point 2) (i : Fin 3) :
    eventSwap x i = x (Equiv.swap (1 : Fin 3) 2 i) := by
  change place ((Reading.event x).1) (swap (Reading.event x).2) i = _
  fin_cases i
  · change place ((Reading.event x).1) (swap (Reading.event x).2) 0 =
      x (Equiv.swap (1 : Fin 3) 2 0)
    rw [place_time,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl
  · change place ((Reading.event x).1) (swap (Reading.event x).2) (0 : Fin 2).succ =
      x (Equiv.swap (1 : Fin 3) 2 1)
    rw [Reading.place_tail,Equiv.swap_apply_left,swap_zero]
    rfl
  · change place ((Reading.event x).1) (swap (Reading.event x).2) (1 : Fin 2).succ =
      x (Equiv.swap (1 : Fin 3) 2 2)
    rw [Reading.place_tail,Equiv.swap_apply_right,swap_one]
    rfl

theorem eventSwap_preserving : MeasurePreserving eventSwap volume volume := by
  have he : eventSwap =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2)).symm := by
    funext x i
    exact eventSwap_coord x i
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2)).symm

theorem kernel_swap {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {k : ℕ} (l : Fin k → Fin 2) (x : Config 2 k) :
    kernel Q k l (fun i => Reading.event.symm ((Reading.event (x i)).1,swap (Reading.event (x i)).2)) =
      kernel Q k l x := by
  change kernel Q k l (fun i => eventSwap (x i)) = kernel Q k l x
  simp_rw [show (fun i => eventSwap (x i)) = (fun i j => x i (Equiv.swap (1 : Fin 3) 2 j)) from
    funext fun i => funext (eventSwap_coord (x i))]
  exact kernel_coordPerm hν hS hp hQ (Equiv.swap 1 2) l x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
