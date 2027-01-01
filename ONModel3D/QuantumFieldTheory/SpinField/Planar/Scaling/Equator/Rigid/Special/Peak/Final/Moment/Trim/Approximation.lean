module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite sums of one-sided series approximations with separate coefficient and remainder costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

namespace Trim

variable {R E h D' : ℝ} {u₁ u₂ : ℝ → ℝ}

def Approx (C E : ℝ) (f : ℝ → ℝ) :=
  ∃ k : ℝ → ℝ, Series C k ∧ ∀ t ∈ Icc (0:ℝ) (1/2), |k t-f t| ≤ E

namespace Approx

theorem mono (hu : Approx C E u₁) (hc : C ≤ D) (he : E ≤ D') : Approx D D' u₁ := by
  obtain ⟨k,hk,hh⟩ := hu
  exact ⟨_,hk.mono hc,fun t ht => (hh t ht).trans he⟩

theorem exact_series (hu : Series C u₁) : Approx C 0 u₁ :=
  ⟨_,hu,fun _ _ => by simp⟩

theorem zero : Approx 0 0 (fun _ => 0) :=
  exact_series ⟨fun _ => 0,fun _ => abs_zero.le,fun _ _ => by simp⟩

theorem scale (hu : Approx C E u₁) (r : ℝ) : Approx (|r| *C) (|r| *E) (fun t => r*u₁ t) := by
  obtain ⟨k,hk,hh⟩ := hu
  refine ⟨_,hk.scale r,fun t ht => ?_⟩
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hh t ht) (abs_nonneg _)

theorem add (hu : Approx C E u₁) (hv : Approx D D' u₂) :
    Approx (C+D) (E+D') (fun t => u₁ t + u₂ t) := by
  obtain ⟨k,hk,hh⟩ := hu
  obtain ⟨l,hl,hi⟩ := hv
  refine ⟨_,hk.add hl,fun t ht => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hh t ht) (hi t ht))

theorem sum {α : Type} (s : Finset α) {v : α → ℝ → ℝ}
    (hu : ∀ i ∈ s, Approx C E (v i)) :
    Approx (s.card*C) (s.card*E) (fun t => ∑ i ∈ s, v i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    have hh := hu i (Finset.mem_insert_self ..)
    have hg := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hi,add_comm C,add_comm E] using hh.add hg

end Approx
end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
