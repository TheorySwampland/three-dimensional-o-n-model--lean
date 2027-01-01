module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Variation of a panel reading under a translation. The
multiplier on sites allows comparison on the parent lattice
before passing to arbitrary translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

def Change (q : Letters A) (b k radius reach : ℕ) (C : ℝ) (F : Reverse.Row A N) : Prop :=
  ∀ n ≤ radius, ∀ v ∈ box reach, ∀ (h : τ (b • v) (box n) ⊆ box N)
    (h₀ : τ 0 (box n) ⊆ box N) (f : Test A n) {T : ℝ}, normAt q k f ≤ T →
      |F (place h f) - F (place h₀ f)| ≤ C*T

namespace Change

theorem mono (h : Change P b k r o C F) (hk : k ≤ j) (hr : n ≤ r)
    (ho : m ≤ o) (hc : C ≤ D) : Change P b j n m D F := by
  intro n hn v hv hi h₀ f T hf
  exact (h n (hn.trans hr) v (box_subset ho hv) hi h₀ f
    ((normAt_mono _ hk _).trans hf)).trans (mul_le_mul_of_nonneg_right hc
      ((normAt_nonneg ..).trans hf))

theorem add (h : Change P b k n m C F) (g : Change P b k n m D G) :
    Change P b k n m (C+D) (F+G) := by
  intro a ha v hv hi h₀ f T hf
  rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h a ha v hv hi h₀ f hf)
    (g a ha v hv hi h₀ f hf))

theorem scale (h : Change P b k n m C F) (a : ℝ) :
    Change P b k n m (|a| *C) (a • F) := by
  intro i h' v hv hi h₀ f T hf
  rw [LinearMap.smul_apply,LinearMap.smul_apply,← smul_sub,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i h' v hv hi h₀ f hf) (abs_nonneg _)

theorem one (h : Change P 1 k n m C F) (hn : j ≤ n) (hv : v ∈ box m)
    (hi : τ v (box j) ⊆ box N) (h₀ : τ 0 (box j) ⊆ box N)
    {f : Test A j} (hf : normAt P k f ≤ T) :
    |F (place hi f) - F (place h₀ f)| ≤ C*T := by
  simpa only [one_smul] using! h j hn v hv (by rwa [one_smul]) h₀ f hf

end Change

theorem input_unit {f : Test A n} (hk : 1 ≤ k) (hf : normAt P k f ≤ T) (u t : ℕ) :
    Input P k t u 1 T f :=
  ⟨one_pos,le_rfl,(normAt_nonneg ..).trans hf,hf,
    by rw [one_pow,one_mul]; exact (normAt_mono _ hk _).trans hf⟩

theorem below (B L : ℕ) : gain (-(B:ℝ)) L ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem local_change (h : Local P k j d B o C F) (hk : 1 ≤ k) :
    Change P 1 k (room B o) (spread B o) (2*C) F := by
  intro n hn v hv hi h₀ f T hf
  have hg := input_unit hk hf d j
  have h₁ := h n hn (1 • v) (by rwa [one_smul]) hi f (below ..) hg
  have h₂ := h n hn 0 (by rw [Critical.mem_box_norm,norm_zero]; exact Nat.cast_nonneg _) h₀ f (below ..) hg
  rw [one_pow,one_mul] at h₁ h₂
  rw [two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
