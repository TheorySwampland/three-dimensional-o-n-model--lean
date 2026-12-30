module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Sequence
import Mathlib.Tactic.Abel

/-! A finite source drives a state with a pin at the central time.
Its measured value plus the source satisfies a causal recurrence,
with one additional term from the initial state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Finset Meet.Green Meet.Resolvent

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C) (F : E →L[ℝ] H) (R : H →L[ℝ] E)

abbrev Source (X E : Type*) (n : ℕ) := Data X E (interval n)

def drive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (F : E →L[ℝ] H) (n : ℕ) :
    Source X E n →L[ℝ] Source X H n :=
  (ContinuousLinearMap.fst ℝ X _).prod
    (ContinuousLinearMap.pi fun j => F.comp
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X _)))

def state (n : ℕ) (i : ℤ) : Source X E n →L[ℝ] H :=
  (solve M (interval n) i).comp (drive X F n)

def input (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (i : ℤ) : Source X E n →L[ℝ] E :=
  if hi : i ∈ interval n then
    (ContinuousLinearMap.proj (⟨i,hi⟩ : ↥(interval n))).comp (ContinuousLinearMap.snd ℝ X _)
  else 0

def coeff (n : ℕ) (i : ℤ) : Source X E n →L[ℝ] E :=
  R.comp (state M F n i) + input X E n i

def remainder (T : H →L[ℝ] H) (F : E →L[ℝ] H) (R : H →L[ℝ] E) :=
  T - F.comp R

def kernel (T : H →L[ℝ] H) (F : E →L[ℝ] H) (R : H →L[ℝ] E) (k : ℕ) :=
  R.comp (((remainder T F R) ^ k).comp F)

variable {M F R} {n : ℕ}

theorem input_mem (f : Source X E n) {i : ℤ} (hi : i ∈ interval n) :
    input X E n i f = f.2 ⟨i,hi⟩ := by
  rw [input,dite_eq_left hi]
  rfl

theorem coeff_apply (f : Source X E n) (i : ℤ) :
    coeff M F R n i f = R (state M F n i f) + input X E n i f := rfl

theorem center (h : Right M) (F : E →L[ℝ] H) (f : Source X E n) :
    P (state M F n 0 f) = f.1 :=
  h.pin (drive X F n f)

theorem step (h : Right M) (F : E →L[ℝ] H) (f : Source X E n) {i : ℤ}
    (hi : i ∈ interval n) :
    state M F n (i+1) f = T (state M F n i f) + F (input X E n i f) := by
  rw [input_mem f hi,add_comm (T _)]
  exact sub_eq_iff_eq_add.mp (h.step (drive X F n f) ⟨i,hi⟩)

theorem advance (h : Right M) (F : E →L[ℝ] H) (R : H →L[ℝ] E) (f : Source X E n)
    {i : ℤ} (hi : i ∈ interval n) :
    state M F n (i+1) f =
      remainder T F R (state M F n i f) + F (coeff M F R n i f) := by
  rw [step h F f hi,coeff_apply,remainder,_root_.sub_apply,ContinuousLinearMap.comp_apply,map_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
