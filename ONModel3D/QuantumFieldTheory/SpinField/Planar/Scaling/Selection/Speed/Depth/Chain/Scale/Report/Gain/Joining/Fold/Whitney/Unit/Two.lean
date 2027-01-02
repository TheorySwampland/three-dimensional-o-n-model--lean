module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Unit.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Sparse
import Mathlib.Tactic.Positivity

/-! The two reference records consist of the same measured sites. Test their raw products before taking a reciprocal square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Unit

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open Meet (PositiveScale depth window lower_depth)
open Relay.Positive (Range Estimate divisor cash)
open Asymptotics
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m s j k L n : ℕ} {ξ H M Z α a W : ℝ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {P w : ℕ → ℝ} {d : ℕ → X} {x x' : X}
    {p : Read.Budget k}
local notation "ord" => (-(j:ℤ))
local notation "v" => divisor mark U s ord x n
local notation "u" => divisor mark U (s+1) ord x' n
local notation "r" => Entry.thin m 16 j
local notation "W₀" => ([(0,n,0)] : List Signal.Mark)
local notation "S" => Survey.sites K r W₀
local notation "Q" => Profile.test U s ord
local notation "Q'" => Profile.test U (s+1) ord

set_option maxHeartbeats 2000000 in
theorem compare {L' : ℕ}
    (ha : Growth ν ξ H) (hM : 1 ≤ M) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hn : Range m j n) (hz : ∀ i y, |mark i y| ≤ Z)
    (h : Expense.Record K 16 j W₀)
    (hb : ∀ s t, Baseline U s t) (hc : ∀ s t, Consistent U s t)
    (he : ∀ s t S₀, Profile.base ∘ Profile.test U s t («S» := S₀) = mean (q s t) S₀)
    (h₁ : Estimate ν mark (q s ord) U s ord x k j L n α M)
    (h₂ : Estimate ν mark (q (s+1) ord) U (s+1) ord x' k j L' n α M)
    (hp : Read.Rates p j α a (cap m H M) Z 1)
    (h₃ : StableLaw K (Layout.budget m 1) j k (Arm.test α k j) (1/2)
      (exp (-Read.precision a (cap m H M)*j)) (table (hb s ord) S x))
    (h₄ : StableLaw K (Layout.budget m 1) j k (Arm.test α k j) (1/2)
      (exp (-Read.precision a (cap m H M)*j)) (table (hb (s+1) ord) S x'))
    (hs : Mark.Laws K U s j p x x' (exp (-(Read.precision a (cap m H M)+1)*j))) :
    |Read.value k p.t (v) - Read.value k p.t (u)| ≤ exp (-a*j) := by
  let i : Survey.Index W₀ := ⟨0,by simp⟩
  have hj : 1 ≤ j := (by decide : 1 ≤ 2).trans h.large'
  obtain ⟨h₅,h₆,h₇⟩ := paid (K := K) ha hM hL hj hn (hc s ord) (he s ord) h₁
  obtain ⟨h₈,h₉,h₁₀⟩ := paid (K := K) ha hM hL' hj hn (hc (s+1) ord) (he (s+1) ord) h₂
  have hZ : ∀ i y, |mark i y| ≤ p.Z := by rw [hp.marker]; exact hz
  rw [← hp.radius,← hp.tail] at h₃ h₄
  rw [← hp.radius] at h₆ h₇ h₉ h₁₀
  rw [← hp.bound] at h₇ h₁₀
  have hp₁ := Mark.cost i (hb s ord) (hc s ord) hZ (h₃ (Nat.zero_le _) (Mark.pair h i))
  have hp₂ := Mark.cost i (hb (s+1) ord) (hc (s+1) ord) hZ (h₄ (Nat.zero_le _) (Mark.pair h i))
  have hr : Read.Similar (table (hb s ord) S x) (table (hb (s+1) ord) S x')
      (Mark.reference K 16 j W₀ i) k p.t (exp (-(Read.precision a (cap m H M)+1)*j)) :=
    hs (hb s ord) (hb (s+1) ord) _ h.sites (Nat.zero_le j) (Mark.pair h i)
  have hq := (hr.scale (pow_pos p.lower _) (Mark.bounded hZ)).trans hp.smaller
  unfold Read.row at hq
  rw [Mark.raw i (hb s ord) (hc s ord),Mark.raw i (hb (s+1) ord) (hc (s+1) ord)] at hq
  have hu := Read.root_cost p h₅ h₈ h₆ h₉ h₇ h₁₀ hp₁ hp₂ hq
  exact hu.trans ((div_le_self p.nonneg p.base).trans_eq (by rw [hp.error]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Unit
end
