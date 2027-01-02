module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Attach one exponential price to the complete exterior fine row at every live radius and every child position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Relay
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}
open Recovery.Letter (Word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ × ℕ → Letters A}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}

open TreeJet (late_high late_stage)

def Allowed (F : Flow.Frame κ) (b : Book κ) (Q : Channel (width m) A)
    (U : ℤ → Expansion ℕ A X) (lab : Fin 2 → A → ℝ)
    (K k s j : ℕ) (H : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ d, Band.Live F K j d →
  ∀ {N B n i : ℕ} {p : Site} {R ρ r : Spacing} {ε : ℝ} (h : Layout.Context Q N j B n p R ρ F b ε r)
    (hi : i ≤ n), Layout.level F.ratio r i = Axis.scale F d j →
      ∀ (z : κ) (y : ↥(Layout.domain m j) → A),
      testNorm k 1 (Compare.raw b z (fun w => Compare.fine h hi z w lab U s x) y)
        ≤ exp (H*j)

theorem allowed (hs : Base.Sample l T Q lab U q W k) (he : F.ends = b.ends)
    (hK : 1 ≤ K) :
    ∃ H : ℝ, ∀ᶠ z : ℕ × ℕ in late l T, Allowed F b Q U lab K k z.1 z.2 H := by
  let ε := Real.log F.period
  have hε := Real.log_pos F.period_gt
  let D := 1+Base.markPower k (length b)
  refine ⟨2*ε*D,?_⟩
  filter_upwards [hs.quote F hK hε,
    late_high.eventually (Base.beyond (show 0 < 2*ε from mul_pos two_pos hε) (weight b))]
    with z ht hw x hx d hd N B n i p R ρ r ε' h hi hr c y
  have hm : (Axis.scale F d z.2).val ≤ exp (ε*z.2) := by
    unfold ε
    rw [mul_comm,Real.exp_natCast_mul,Real.exp_log F.period_pos]
    exact Band.below_top ..
  obtain ⟨h₂,hR,_,ha,hf,hq,_⟩ := ht x hx d hd hm
  have hu := paid (hs.baseline _ _) (hs.actual z) h₂ hR ha he hr hf hq hw h hi c y
  refine hu.trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  unfold D ε
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
