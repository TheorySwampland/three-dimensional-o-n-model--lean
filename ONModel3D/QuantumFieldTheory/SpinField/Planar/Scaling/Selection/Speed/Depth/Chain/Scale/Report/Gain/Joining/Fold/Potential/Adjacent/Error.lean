module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Division
import Mathlib.Tactic.Positivity

/-! Control finite linear combinations of fields modulo translations, including coefficients depending on the moving time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

open Perturb.Pick (Price Accurate)
open Actual.Residual (absorb_nat)

def Error (l : Filter I) (y : I → ℝ) (hh : ∀ i, Homogeneous (q i))
    (n : ℕ) (V : ∀ i, Hilbert (q i)) : Prop :=
  ∀ k ≥ (2:ℕ), ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in l,
    Rep (hh i) k e (C*y i^n) b (y i^(-(u:ℝ))) (V i)

def Bounded (l : Filter I) (c : I → ℝ) : Prop := ∃ C ≥ (0:ℝ), ∀ᶠ i in l, |c i| ≤ C

theorem Bounded.const (l : Filter I) (c : ℝ) : Bounded l (fun _ => c) :=
  ⟨|c|,abs_nonneg _,.of_forall fun _ => le_rfl⟩

theorem Bounded.pow (hy : PositiveScale l y) (n : ℕ) : Bounded l (fun i => y i^n) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos] with i hp he
  rw [abs_of_pos (pow_pos hp _)]
  exact pow_le_one₀ hp.le he

theorem Error.price (h : Error l y hh n V) (hy : PositiveScale l y) :
    Price l y hh (fun _ => 0) n V (fun _ => 0) :=
  ⟨(Price.zero hy hh (fun _ => 0) n).1,h⟩

theorem Error.make (h : ∀ k ≥ (2:ℕ), ∃ e > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ,
    ∀ᶠ i in l, Rep (hh i) k e (y i^n) b (y i^(-(u:ℝ))) (V i)) : Error l y hh n V := by
  intro k hk
  obtain ⟨e,he,b,hb,u,ht⟩ := h k hk
  exact ⟨e,he,b,hb,u,1,zero_le_one,by simpa only [one_mul] using ht⟩

theorem Error.scale (h : Error l y hh n V) (hy : PositiveScale l y)
    {c : I → ℝ} (hc : Bounded l c) :
    Error l y hh n (fun i => c i • V i) := by
  obtain ⟨D,hD,hc⟩ := hc
  intro k hk
  obtain ⟨e,he,b,hb,u,C,hC,ht⟩ := h k hk
  refine ⟨e,he,b,hb,u+1,D*C,by positivity,?_⟩
  have h₀ : -((u+1:ℕ):ℝ) < -(u:ℝ) := neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  filter_upwards [hy.pos,ht,hc,absorb hy h₀ D] with i hp ht hc ha
  rw [mul_assoc]
  exact (ht.scale (c i)).mono le_rfl le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
    le_rfl ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _)).trans ha)

theorem Error.add (h : Error l y hh n V) (g : Error l y hh n W)
    (hy : PositiveScale l y) : Error l y hh n (fun i => V i + W i) :=
  ((h.price hy).add (g.price hy) hy).2

theorem Error.sub (h : Error l y hh n V) (g : Error l y hh n W)
    (hy : PositiveScale l y) : Error l y hh n (fun i => V i - W i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.scale hy (Bounded.const _ (-1))) hy

theorem Error.sum {J : Type} {T : Finset J} {X : J → ∀ i, Hilbert (q i)}
    (hy : PositiveScale l y) (h : ∀ j ∈ T, Error l y hh n (X j)) :
    Error l y hh n (fun i => ∑ j ∈ T, X j i) :=
  (Price.sum (X := X) (F := fun _ _ => 0) hy (fun j hj => (h j hj).price hy)).2

theorem Error.congr (h : Error l y hh n V) (hv : ∀ᶠ i in l, V i = W i) :
    Error l y hh n W := by
  intro k hk
  obtain ⟨e,he,b,hb,u,C,hC,ht⟩ := h k hk
  refine ⟨e,he,b,hb,u,C,hC,?_⟩
  filter_upwards [ht,hv] with i ht hv
  rwa [← hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
