module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translated difference kills constants. Its spatial price
depends on the displacement but not on the outer radius. -/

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

def gap (hn : M ≤ N) (hv : τ v (box M) ⊆ box N) (F : Reverse.Row A N) : Reverse.Row A M :=
  F.comp (place hv) - F.comp (lift hn)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem gap_apply (hn : M ≤ N) (hv : τ v (box M) ⊆ box N)
    (F : Reverse.Row A N) (f : Test A M) :
    gap hn hv F f = F (place hv f) - F (lift hn f) := rfl

theorem gap_cost (hp : ∀ S x, 0 < entries P S x) (hh : Homogeneous P)
    (hk : 0 < k) (hC : 0 ≤ C) (hF : Update.Dual.Priced P k a C F)
    (hv : v ∈ box r) (h : r+M ≤ N) :
    Cost P k a (2*(1+(r:ℝ))^a*C) (gap ((Nat.le_add_left ..).trans h) (move_inside hv h) F) := by
  refine ⟨?_,?_⟩
  · rw [gap_apply]
    change F 1 - F 1 = 0
    exact sub_self _
  intro n hn f
  have he {u : Site} (hu : u ∈ box r) :
      |F (place (move_inside hu h) (lift hn f))| ≤ (1+(r:ℝ))^a*C*(1+n)^a*normAt P k f := by
    have hm := (Nat.add_le_add_left hn r).trans h
    have ht := hF _ hm (place (move_inside hu (le_refl (r+n))) f)
    rw [Translate.lift_place,Translate.norm_place hp hh hk] at ht
    rw [Translate.place_lift]
    have h₁ : 1+((r+n:ℕ):ℝ) ≤ (1+r)*(1+(n:ℝ)) := by
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) n)]
    refine ht.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ a) hC).trans_eq ?_) (normAt_nonneg ..))
    rw [mul_pow]
    ring
  have h₀ := he (Drift.origin r)
  rw [Drift.zero_place ((Nat.le_add_left M r).trans h)] at h₀
  rw [gap_apply]
  refine (abs_sub _ _).trans ((add_le_add (he hv) h₀).trans_eq ?_)
  ring

theorem gap_bound (hF : Cost P k a C F) (f : Test A N) :
    |F f| ≤ C*(1+N)^a*normAt P k f := by
  simpa only [Reverse.lift_self] using hF.bound _ le_rfl f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
