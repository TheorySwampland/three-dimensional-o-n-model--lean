module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Predict
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the translated difference along the reverse
prediction. A single panel size is used throughout. -/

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

open Reverse (band band_apply lift_lift lift_self normAt_lift normAt_sub predict_contract along)
open Finset
variable [Nonempty A] {e : ℝ} {L₀ t₀ : ℕ}

open Actual.Drift (Change)
variable {F₀ W₀ : ℕ → Reverse.Row A N} {c ω P₀ : ℝ}






def path (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q₀ i) κ)
    (z : Chart (width m) B D o N) (hv : v ∈ box B) (ht : t ≤ D*o)
    (hn : n ≤ limit (wide (width m) B D) o) (f : Test A n) (i : ℕ)
    (Y : ℕ → Reverse.Row A N) (j : ℕ) : ℝ :=
  gap (M := (limit (wide (width m) B D) o)) (N := N) (A := A) z.fit (z.place ((Nat.sub_le t j).trans ht) hv) (Y (i+j))
    (Chain.Scale.Report.Gain.Spatial.clipped hc hκ (fun j => hq (i+j)) hn f j)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
omit [Nonempty A] in
theorem first (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q₀ i) κ)
    (z : Chart (width m) B D o N) (hv : v ∈ box B) (ht : t ≤ D*o)
    (hn : n ≤ limit (wide (width m) B D) o) (f : Test A n) (i : ℕ)
    (Y : ℕ → Reverse.Row A N)
    (h' : τ ((width m)^t • v) (box n) ⊆ box N) (h₀ : τ 0 (box n) ⊆ box N) :
    Multiple.path hc hκ hq z hv ht hn f i Y 0 =
      Y i (place h' f) - Y i (place h₀ f) := by
  unfold path
  rw [gap_apply]
  change Y i (place (z.place ht hv) (lift hn f)) - Y i (lift z.fit (lift hn f)) = _
  rw [Translate.place_lift,lift_lift,Drift.zero_place (hn.trans z.fit)]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
omit [Nonempty A] in
theorem following_step (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q₀ i) κ)
    (z : Chart (width m) B D o N) (hv : v ∈ box B) (ht : t ≤ D*o)
    (hn : n ≤ limit (wide (width m) B D) o) (f : Test A n) (i : ℕ)
    (Y : ℕ → Reverse.Row A N)
    {j : ℕ} (hj : j < t) :
    let g := Chain.Scale.Report.Gain.Spatial.clipped hc hκ (fun j => hq (i+j)) hn f j
    let u := (width m)^(t-(j+1)) • v
    let h := z.place ((Nat.sub_le t (j+1)).trans ht) hv
    ∃ h' : τ ((width m) • u) (box (limit (wide (width m) B D) o)) ⊆ box N, (width m) • u ∈ box (limit (wide (width m) B D) o) ∧
      Multiple.path hc hκ hq z hv ht hn f i Y j = gap (M := (limit (wide (width m) B D) o)) (N := N) (A := A) z.fit h' (Y (i+j)) g ∧
      Multiple.path hc hκ hq z hv ht hn f i Y (j+1) =
        gap (M := (limit (wide (width m) B D) o)) (N := N) (A := A) z.fit h (Y (i+j+1)) (Reverse.predict hc hκ hq (limit (wide (width m) B D) o) (i+j) g) := by
  intro g u h
  have hu : (width m) • u = (width m)^(t-j) • v := by
    unfold u
    rw [← mul_smul,← pow_succ',show t-(j+1)+1=t-j by omega]
  have h₁ := z.shift _ ((Nat.sub_le t j).trans ht) _ hv
  rw [← hu] at h₁
  refine ⟨move_inside h₁ (by have := z.cover; omega),h₁,?_,rfl⟩
  exact (show ∀ w : Site, w=(width m)^(t-j) • v → ∀ h' : τ w (box (limit (wide (width m) B D) o)) ⊆ box N,
      Multiple.path hc hκ hq z hv ht hn f i Y j = gap z.fit h' (Y (i+j)) g from
    fun w he h' => by subst w; rfl) _ hu _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
