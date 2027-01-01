module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fund
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose all late-depth estimates at once. The lower endpoint of the physical window is left unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1700000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open Survey (shell thickness extentBox Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m g k n L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε η α C C₀ M : ℝ} {v : Price ν m ε}
    {q : ℕ → ℤ → Letters A} {mark : Fin 2 → A → ℝ}
    {hc : Meet.Mixing.Interior K} {w : List Signal.Mark}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "S" => box (extentBox m j)
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "Q" => q s (-(j:ℤ))

def Deep (v : Price ν m ε) (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (U : ℤ → Expansion ℕ A X) (g k n : ℕ) (C₀ M : ℝ) (s j : ℕ) : Prop :=
  v.Late j M ∧ 8 ≤ exp (ε*j) ∧ v.C*Record.factor m g*C₀ ≤ exp (ε*j) ∧
  Available v hc β U k (Expense.precision ε (exponent v.C C₀ M m) n) s j ∧
  ∀ x, ‖x‖ ≤ 1 → Census K U s j k n x (exp (ε*j))

omit [Nonempty A] in
theorem depth (v : Price ν m ε) (hp : Production l N K U)
    (hc : Meet.Mixing.Interior K) (hi : Internal l N β U) (hr : Respects β K)
    (g k n : ℕ) (C₀ M : ℝ) :
    ∃ d, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), Deep v hc β U g k n C₀ M s j := by
  have he : Tendsto (fun j : ℕ => exp (ε*j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop v.positive)
  refine later_iff.mp ?_
  filter_upwards [late_high.eventually (v.late M),late_high.eventually (he.eventually_ge_atTop 8),
    late_high.eventually (he.eventually_ge_atTop (v.C*Record.factor m g*C₀)),
    stages v hp hc hr hi k (Expense.precision ε (exponent v.C C₀ M m) n),
    census hp.sparse k n v.positive] with a hv hx hy ha hb
  exact ⟨hv,hx,hy,ha,hb⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem marker_bound (mark : Fin 2 → A → ℝ) :
    ∃ M ≥ (1:ℝ), ∀ i x, |mark i x| ≤ M := by
  let f (z : Fin 2 × A) := |mark z.1 z.2|
  refine ⟨max 1 (univ.sup' univ_nonempty f),le_max_left ..,fun i x => ?_⟩
  exact (le_sup' f (mem_univ (i,x))).trans (le_max_right ..)

def rate (η : ℝ) (n : ℕ) := η / ((11*n+3:ℕ):ℝ)

theorem rate_pos (hη : 0 < η) (n : ℕ) : 0 < rate η n := by unfold rate; positivity

theorem rate_paid (η : ℝ) (n j : ℕ) :
    exp (rate η n*j)^(11*n+3) = exp (η*j) := by
  rw [← exp_natCast_mul,rate,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
