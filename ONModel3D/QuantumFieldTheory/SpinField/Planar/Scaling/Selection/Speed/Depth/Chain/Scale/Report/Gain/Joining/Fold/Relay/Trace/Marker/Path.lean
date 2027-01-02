module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Predict the normalized point on a smaller concentric ring. The uniform estimate comes from the physical magnetic units at a fixed ratio of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Fold.Lag.Puncture.Initial (Stage Late)
open Restore.Terminal (point_mem)
open Wedge (tolerance)
open Exchange.Cost (Rate)
open Relay.Layout (Placed domain)
open Relay.Positive (Estimate divisor)
open scoped Classical Topology

variable {A : Type} [Fintype A] {ν : State} {m L N j d a k B n : ℕ}
    {K : Channel (width m) A} {p : Site} {t : Rate k}
    {α C ε γ η M Z H χ : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {hc : Meet.Mixing.Interior K}

local notation "D₀" => (TreeJet.Layout.outer m (j^N) a p : Set Site)
local notation "D₁" => (TreeJet.Layout.outer m (j^N) d p : Set Site)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A} {s j₀ : ℕ}
    {lab : Fin 2 → A → ℝ} {w : Expense.Price ν m (t.high/2)} {θ : ℝ}
    {ρ : Spacing}
local notation "a₀" => divisor lab U s (-(j₀:ℤ)) x n

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem path (ha : Growth ν α C)
    (st : Stage w hc β N j k L B (t.s j) (t.τ j) Q) (hl : Late w N j Z)
    (g : Placed m N j a p) (hₐ : a = ⌊ρ.val*n⌋₊) (hρ : ρ.val ≤ 1)
    (hM : 0 ≤ M) (hZ : 1 ≤ Z) (hf : Expense.Marked β lab) (hm : ∀ i x, |lab i x| ≤ Z)
    (hn : n ≤ width m * width m^j) (hcap : cap C M Z m ≤ t.cap)
    (hB : 2*M*(C*(2/ρ.val))*exp (3*(t.high/2)*j) ≤ t.B j)
    (hu : Estimate ν lab q U s (-(j₀:ℤ)) x k j₀ L n θ M)
    (ht : Arm.test θ k j₀ = t.s j) (i : Fin 2) :
    let u := Exchange.Lift.read lab a₀ i
    (∀ y, testNorm k (t.s j) (u y) ≤ t.M j) ∧
    ∃ v : Entry.Output A (TreeJet.Layout.report m (j^N) a p) → Direction,
      TreeJet.Pair Q k (t.s j) D₀ (fun y => u (y ⟨p,point_mem g⟩))
        (report (g.sample hc) v) (t.M j) (t.η j) ∧
      ∀ y, testNorm k (t.s j) (v y) ≤ t.B j := by
  intro u
  have hz := zero_le_one.trans hZ
  have hb (i y) : testNorm k (t.s j) (PowerSeries.C (lab i y)) ≤ Z := by
    rw [testNorm,radius_C,realNorm_eq]
    exact hm i y
  obtain ⟨f,_,hg,hw⟩ := st.forecast g (point_mem g) hl (hf.source k) hz hb
  have he := scale ha hM hZ g.positive st.level hn hu
  rw [ht] at he
  have hs : exp (10*j)*exp (Expense.exponent C M (2*Z) m * j) ≤ t.M j := by
    rw [Rate.M,← exp_add,← add_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _)
  have hc' : testNorm k (t.s j) a₀ * exp (10*j) ≤ t.M j := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_right (apply_nonneg ..) hZ).trans he) (exp_pos _).le).trans hs
  refine ⟨?_,fun y => a₀*f i y,?_,?_⟩
  · intro y
    rw [show u y = PowerSeries.C (lab i y) * a₀ from rfl,test_scale]
    refine (mul_le_mul_of_nonneg_right (hm i y) (apply_nonneg ..)).trans ?_
    rw [mul_comm]
    exact he.trans ((le_mul_of_one_le_left (exp_pos _).le
      (one_le_exp_iff.mpr (by positivity : 0 ≤ 10*(j:ℝ)))).trans hs)
  · have hv : (fun y : ↥(domain m j) → A => u (y ⟨p,point_mem g⟩)) =
        (fun _ => a₀) * (fun y => PowerSeries.C (lab i (y ⟨p,point_mem g⟩))) :=
      funext fun _ => mul_comm _ _
    rw [hv]
    refine ((hg i).scale a₀).link.mono (Set.Subset.refl _) hc' ?_
    rw [mul_left_comm _ (t.τ j)]
    exact (mul_le_mul_of_nonneg_left hc' (exp_pos _).le).trans (Positive.early t j)
  intro y
  have hv := Fold.Lag.Puncture.Initial.divisor_price w hM hu (by rw [ht]; exact hw i y)
  rw [ht] at hv
  refine hv.trans (le_trans ?_ hB)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ratio ha hₐ hρ (by have := g.room.minimum; omega) L) (by positivity)) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
