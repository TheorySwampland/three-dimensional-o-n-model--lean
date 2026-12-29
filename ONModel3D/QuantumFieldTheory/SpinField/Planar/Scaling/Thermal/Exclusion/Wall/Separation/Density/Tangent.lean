module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Backstep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Uniform

/-! The same positive transverse displacement can be used on either
side of a gap. Reflect only the coordinate normal to the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide hiding flip
open Stress.Fixed.Shell.Slide renaming flip → reflect
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState shift)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : ι → Observable} {C : ℝ} {i k : Fin 3} {a b : ι → ℤ} {q : ℕ}

def push (k : Fin 3) (m : ℕ) (X : Observable) : Observable :=
  shift (Pi.single k (m : ℤ)) X

@[simp] theorem push_zero (k : Fin 3) (X : Observable) : push k 0 X = X := by
  simp [push,QFTInfra.LatticeMaximalCorrelation.shift_zero]

theorem upper_zero (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hn : Tendsto n l atTop) (hC : 0 < C)
    (hl : ∀ᶠ j in l, Local (lower i (a j)) (X j) ∧ pair ν i (a j) (X j) (X j) ≤ C)
    (hu : ∀ᶠ j in l, Local (upper i (b j)) (Y j) ∧ pair ν i (b j) (Y j) (Y j) ≤ C)
    (hg : ∀ᶠ j in l, a j + (ratioCost * (2*n j) : ℕ) ≤ b j)
    (h : ∀ t, Far l n q t →
      Tendsto (fun j => raw ν (X j) (push k (t j) (Y j))) l (𝓝 0)) :
    Tendsto (fun j => raw ν (X j) (Y j)) l (𝓝 0) := by
  have hd : Bound l n (fun j m => raw ν (X j) (push k m (Y j))) C := by
    filter_upwards [hl,hu,hg] with j hj hy hgap
    intro m d t _ hd hmd
    exact correlation_bound hr hik hj.1 hy.1 hC.le hj.2 hy.2 m t hd
      ((add_le_add_right (Int.ofNat_le.mpr (Nat.mul_le_mul_left ratioCost hmd)) _).trans hgap)
  simpa only [push_zero] using hd.zero hn hC h

private theorem raw_flip (hr : IsReflectionPositiveState ν.toMeasure) (i : Fin 3)
    {P Q : Observable} (hp : IsBoundedObservable P) (hq : IsBoundedObservable Q) :
    raw ν (reflect i 0 P) (reflect i 0 Q) = raw ν P Q :=
  Stress.Fixed.Construction.Transfer.invariant
    ((Normal.axis i).mirror_preserving hr (2*0)) (hp.mul hq).1

private theorem push_flip (hik : i ≠ k) (m : ℕ) (P : Observable) :
    push k m (reflect i 0 P) = reflect i 0 (push k m P) := by
  unfold reflect push
  rw [Normal.reflect_shift,Normal.axis_ht,tangential hik m,mul_zero,sub_zero]

private theorem flip_lower {a : ℤ} {P : Observable} (hp : Local (lower i a) P) :
    Local (upper i (-a)) (reflect i 0 P) := by
  apply hp.pull ((Normal.axis i).mirror (2*0))
  intro x hx
  change x i ≤ a at hx
  change -a ≤ (Normal.axis i).mirror (2*0) x i
  rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
  omega

theorem lower_zero (hr : IsReflectionPositiveState ν.toMeasure) (hik : i ≠ k)
    (hn : Tendsto n l atTop) (hC : 0 < C)
    (hl : ∀ᶠ j in l, Local (lower i (a j)) (X j) ∧ pair ν i (a j) (X j) (X j) ≤ C)
    (hu : ∀ᶠ j in l, Local (upper i (b j)) (Y j) ∧ pair ν i (b j) (Y j) (Y j) ≤ C)
    (hg : ∀ᶠ j in l, a j + (ratioCost * (2*n j) : ℕ) ≤ b j)
    (h : ∀ t, Far l n q t →
      Tendsto (fun j => raw ν (push k (t j) (X j)) (Y j)) l (𝓝 0)) :
    Tendsto (fun j => raw ν (X j) (Y j)) l (𝓝 0) := by
  let V := fun j => reflect i 0 (Y j)
  let U := fun j => reflect i 0 (X j)
  have hf (t : ι → ℕ) : (fun j => raw ν (V j) (push k (t j) (U j))) =ᶠ[l]
      (fun j => raw ν (push k (t j) (X j)) (Y j)) := by
    filter_upwards [hl,hu] with j hj hy
    dsimp [V,U]
    rw [push_flip hik,raw_comm]
    exact raw_flip hr i (bounded_shift hj.1.1 (Pi.single k (t j : ℤ))) hy.1.1
  have ht : Tendsto (fun j => raw ν (V j) (U j)) l (𝓝 0) := by
    refine upper_zero (X := V) (Y := U) (a := fun j => -b j) (b := fun j => -a j)
      (q := q) hr hik hn hC ?_ ?_ ?_ (fun t he => (h t he).congr' (hf t).symm)
    · filter_upwards [hu] with j hj
      refine ⟨by simpa only [mul_zero,zero_sub] using hj.1.flip 0,?_⟩
      dsimp [V]
      rw [pair_flip hr hj.1.1,mul_zero,zero_sub,neg_neg]
      exact hj.2
    · filter_upwards [hl] with j hj
      refine ⟨flip_lower hj.1,?_⟩
      dsimp [U]
      rw [pair_flip hr hj.1.1,mul_zero,zero_sub,neg_neg]
      exact hj.2
    · filter_upwards [hg] with j hj
      omega
  exact ht.congr' (by simpa only [push_zero] using hf (fun _ => 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
