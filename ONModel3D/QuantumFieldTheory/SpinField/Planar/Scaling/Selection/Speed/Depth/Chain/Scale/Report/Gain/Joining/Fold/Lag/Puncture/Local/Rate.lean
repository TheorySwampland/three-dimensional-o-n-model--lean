module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Divisor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one absolute growth rate before the requested order. Each subword is charged on the original joint report, whereas only a fixed number of original marks will ever use the strong norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {p : List Signal.Mark} {q : ℕ → ℤ → Letters A} {x : X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {ν : State} {β : Group3 →* Equiv.Perm A} {α C C₀ C₁ H M B γ ξ : ℝ}
local notation "Y₀" => shell m g (thickness 4 j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ))

def Measured (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (v : Letters A) (U : ℤ → Reference.Expansion ℕ A X) (s j k : ℕ) (x : X)
    (p : List Signal.Mark) (H : ℝ) : Prop :=
  let T := Survey.panel K (shell m g (thickness 4 j)) mark p
  Expense.Record K g j p ∧ Units U mark s j k x p H ∧
    ∀ E : Finset (Index p), ∑ o ∈ T.atoms, mean v T.sites (T.joint o) *
      testNorm k 1 (∏ i ∈ E, T.leg (Profile.test U s (-(j:ℤ))) o i x)^72 ≤ exp (H*j)^72

def Rates (l : Filter ℕ) (N : ℕ → ℕ) (P : ℕ → ℝ) (F : Flow.Frame κ) (b : Book κ)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) (α C H : ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
      Measured K g mark (q s (-(j:ℤ))) U s j k x (Contact.marks b t j u) H

theorem subproduct_rate {n : ℕ} (hB : 1 ≤ B) (hn : n ≤ j) (hh : 1+B ≤ H) :
    exp (1*(j:ℝ))*B^n ≤ exp (H*j) := by
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg j)))
  rw [add_mul,Real.exp_add,mul_comm B,exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hB hn).trans
    (pow_le_pow_left₀ (zero_le_one.trans hB)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _)) (exp_pos _).le

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 2000000 in
theorem rates (hr : Whitney.Mark.History K g F b α C)
    (hB : 1 ≤ B) (hp : Density.Unchanged.Priced K g mark q U l F b P N α C B)
    (hu : ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ u, Magnetic.Word.Geometry.Ready α t j u →
        Units U mark s j k x (Contact.marks b t j u) γ)
    (hγ : γ ≤ H) (h : 1+B ≤ H) :
    Rates l N P F b K g mark q U α C H := by
  intro k
  obtain ⟨d,hd⟩ := hu k
  obtain ⟨e,he⟩ := hp k 72 (by decide) 1 one_pos
  refine ⟨max d e,?_⟩
  filter_upwards [hd,he] with s hs ht t hv j hj hj' x hx u hw
  have hh := hr t j (mem_Icc.mp hj).1 u hw
  have hz := hs t hv j hj (by omega) x hx u hw
  obtain ⟨ha,hb⟩ := ht t hv j hj (by omega) x hx u hw
  refine ⟨hh,fun i z => (hz i z).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))),?_⟩
  intro E
  have hl : E.card ≤ j :=
    (card_le_univ E).trans (by simpa [Index] using hh.parcel.count)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (subproduct_rate hB hl h) 72)
  exact Density.Unchanged.Covered.moment _ _ _ _ hb ha
    (pow_nonneg (zero_le_one.trans hB) _) (fun _ _ _ hc =>
      Density.Unchanged.Bounded.product _ _ _ hc E (subset_univ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
