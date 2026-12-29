module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift

/-! Summing the cross-multiplied equations differentiates the common
normalizer without dividing by a single conditional series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type*} [DecidableEq ι] {J : Type*} [Fintype J]

namespace LetterFlow

theorem sum_left (f : J → Row ι hk) (z : Row ι hk) :
    convolve (∑ y, f y) z = ∑ y, convolve (f y) z := by
  funext d
  simp only [convolve,Finset.sum_apply]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun a _ => ?_
  rw [times_comm]
  change multiply _ _ = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => times_comm _ _

theorem sum_right (z : Row ι hk) (f : J → Row ι hk) :
    convolve z (∑ y, f y) = ∑ y, convolve z (f y) := by
  rw [convolve_comm,sum_left]
  exact sum_congr rfl fun _ _ => convolve_comm ..

variable (e : Estimates hk)

omit [Fintype J] in
theorem unit_left (p : Row ι hk) (hp : ∀ d, p d = if d = 0 then ⟨_,regular_one e⟩ else 0)
    (f : Row ι hk) : convolve p f = f := by
  funext d
  rw [convolve,sum_eq_single (0,d)]
  · rw [hp,ite_eq_left rfl]
    exact LinearMap.congr_fun (multiply_one e) _
  · rintro ⟨u,w⟩ h hne
    have hu : u ≠ 0 := by
      rintro rfl
      have hh := mem_antidiagonal.mp h
      rw [zero_add] at hh
      exact hne (Prod.ext rfl hh)
    rw [hp,ite_eq_right hu,times_comm]
    exact map_zero (multiply _)
  intro hn
  exact (hn (mem_antidiagonal.mpr (zero_add d))).elim

theorem centered (p v a : J → Row ι hk)
    (hp : ∀ d, (∑ y, p y d) = if d = 0 then ⟨_,regular_one e⟩ else 0)
    (ha : ∑ y, a y = 0)
    (hc : ∀ x y, convolve (p y) (a x) - convolve (p x) (a y) =
      convolve (convolve (p x) (p y)) (v x - v y)) (x : J) :
    a x = convolve (p x) (v x - ∑ y, convolve (p y) (v y)) := by
  have hu := unit_left e (∑ y, p y) (by simpa only [Finset.sum_apply] using hp)
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => hc x y)
  have hz : convolve (p x) 0 = 0 := by
    funext d
    simp only [convolve,Pi.zero_apply]
    exact sum_eq_zero fun _ _ => map_zero (multiply _)
  simp_rw [convolve_assoc e,convolve_sub] at he
  rw [sum_sub_distrib,sum_sub_distrib,← sum_left,hu,← sum_right,ha,hz,sub_zero,
    ← sum_right,← sum_right,← sum_left,hu,← convolve_sub] at he
  exact he

end LetterFlow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
