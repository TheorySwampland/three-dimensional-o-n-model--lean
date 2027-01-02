module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Fine

/-! Relocate the raw word before projecting to the terminal sensor. This leaves the physical coarse grid untouched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Fold.Lag (normalize insertMarked core product)
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}
open Recovery.Letter (Word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Exchange.Lift (view)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable [Nonempty A]

variable {E : ℤ → Expansion ℕ A X} {J : ℕ}
    {h : Layout.Context Q N J B n p R ρ F b ε r}
    {h₀ : Layout.Context Q N J B n 0 R ρ F b ε r}
    {H : ℝ}

local notation "S₀" => Layout.domain m J

omit [Nonempty A] in
theorem center (h : Layout.Context Q N J B n p R ρ F b ε r) :
    Layout.Context Q N J B n 0 R ρ F b ε r := by
  refine ⟨⟨h.plan.ratio,h.plan.step,fun i hi => ?_⟩,
    h.interior,h.small,h.margin,h.spread,h.left,h.right⟩
  have z := h.plan.zone i hi
  refine ⟨z.base,z.exponent,z.large,z.small,z.sensor,z.short,z.lower,?_⟩
  rw [norm_zero,zero_add]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans z.upper

omit [Nonempty A] in
theorem tracks (h₀ : Layout.Context Q N J B n 0 R ρ F b ε r)
    (h : Layout.Context Q N J B n p R ρ F b ε r) (hi : i ≤ n) (z : κ)
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) :
    Lag.Translate.Tracks p (observable h₀ hi lab E s x z) (observable h hi lab E s x z) := by
  intro y
  simp only [observable,Compare.raw,Compare.combine,Finset.sum_apply,Pi.mul_apply]
  refine sum_congr rfl fun w _ => congrArg (_ * ·) ?_
  simp only [Raw.fine_eq,zero_add]

omit [Fintype A] in
theorem bound {T : Finset Site} {O P : (↥T → A) → Direction}
    (h : Lag.Translate.Tracks p O P) (hp : ∀ y, testNorm k 1 (P y) ≤ M) :
    ∀ y, testNorm k 1 (O y) ≤ M := by
  intro y
  let f (a : Site) := if ha : a-p ∈ T then y ⟨a-p,ha⟩ else Classical.arbitrary A
  have he : view T (fun i => f (p+i)) = y := by
    funext i
    simp [view,f,i.property]
  rw [← he,h f]
  exact hp _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
