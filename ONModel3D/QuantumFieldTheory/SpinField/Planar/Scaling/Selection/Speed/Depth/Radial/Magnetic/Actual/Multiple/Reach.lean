module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Translation estimates for all lattice multiples whose
exponents have passed a fixed multiple of the logarithmic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}
open Actual.Drift (Change)
open Finset

def Reach (b : ℕ) (l : Filter ℕ) (L R : ℕ → ℕ) (q : ℕ → ℕ → Letters A)
    (V : Rows A X S) : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, ∃ k C : ℕ, 2 ≤ k ∧ ∀ D : ℕ,
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i, Near D (L s) (R s) i →
      ∀ h ∈ Set.Icc (C*L s) (D*L s),
      Change (q s i) (b^h) k (limit B (L s)) B (gain ε (L s)) (V s x i)

namespace Reach

theorem zero : Reach b l L R q (S := S) (X := X) (fun _ _ _ => 0) := by
  refine fun _ _ => ⟨2,0,le_rfl,fun _ => .of_forall fun s x _ i _ h _ => ?_⟩
  intro n _ v _ hi h₀ f T hf
  rw [LinearMap.zero_apply,LinearMap.zero_apply,sub_self,abs_zero]
  exact mul_nonneg (Offset.gain_pos ..).le ((normAt_nonneg ..).trans hf)

theorem add (h : Reach b l L R q V) (g : Reach b l L R q W) (hl : Tendsto L l atTop) :
    Reach b l L R q (fun s x i => V s x i + W s x i) := by
  intro B ε
  obtain ⟨k,c,hk,h⟩ := h B (ε-1)
  obtain ⟨j,d,_,g⟩ := g B (ε-1)
  refine ⟨max k j,max c d,hk.trans (le_max_left ..),fun D => ?_⟩
  filter_upwards [h D,g D,hl.eventually (gain_later 2 (sub_lt_self ε one_pos))]
    with s hs gs hp x hx i hi t ht
  rw [two_mul] at hp
  have hu := (Nat.mul_le_mul_right (L s) (le_max_left c d)).trans ht.1
  have hv := (Nat.mul_le_mul_right (L s) (le_max_right c d)).trans ht.1
  exact (((hs x hx i hi t ⟨hu,ht.2⟩).mono (le_max_left k j) le_rfl le_rfl le_rfl).add
    ((gs x hx i hi t ⟨hv,ht.2⟩).mono (le_max_right ..) le_rfl le_rfl le_rfl)).mono
      le_rfl le_rfl le_rfl hp

theorem scale (h : Reach b l L R q V) (hl : Tendsto L l atTop) (t : ℝ) :
    Reach b l L R q (fun s x i => t • V s x i) := by
  intro B ε
  obtain ⟨k,c,hk,h⟩ := h B (ε-1)
  refine ⟨k,c,hk,fun D => ?_⟩
  filter_upwards [h D,hl.eventually (gain_later |t| (sub_lt_self ε one_pos))]
    with s hs hp x hx i hi t' ht
  exact ((hs x hx i hi t' ht).scale t).mono le_rfl le_rfl le_rfl hp

theorem sum {I : Type} {J : Finset I} {U : I → Rows A X S}
    (hl : Tendsto L l atTop) (h : ∀ j ∈ J, Reach b l L R q (U j)) :
    Reach b l L R q (fun s x i => ∑ j ∈ J, U j s x i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact zero
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi)) hl

theorem shift (h : Reach b l L R q V) (hl : Tendsto L l atTop) :
    Reach b l L R (Jet.following q) (fun s x i => V s x (i+1)) := by
  intro B ε
  obtain ⟨k,c,hk,h⟩ := h B ε
  refine ⟨k,c,hk,fun D => ?_⟩
  filter_upwards [h (D+1),hl.eventually_ge_atTop 1] with s hs hL x hx i hi t ht
  exact hs x hx _ (hi.next hL) t ⟨ht.1,ht.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
