module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Production
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
import Mathlib.Tactic.Positivity

/-! Price the actual magnetic reference up to the enlarged spatial horizon while keeping the original test direction, negative layer and report length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z


open Relay.Positive (Estimate Distance divisor)
variable [Nonempty A] {c : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (ha : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (hu : Exchange.Inputs l N K β q U) (hmark : Expense.Marked β mark) (hC : 1 ≤ c) :
    ∃ L₀ ≥ 1, ∃ n₀ ≥ 1, ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late l N,
      ∀ L ≥ L₀, ∀ P : Sensor (A × Tag.Bits) 0 L,
        Exchange.Reads ν ψ e ξ τ β P (q z.1 (-(z.2:ℤ))) →
        ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ n₀, Distance m (c*z.2) n →
          Estimate ν mark (q z.1 (-(z.2:ℤ))) U z.1 (-(z.2:ℤ)) x k z.2 L n a M := by
  let q' := fun s => q s ∘ layer c
  obtain ⟨L₀,hL,n₀,hn,M,hM,h⟩ :=
    Relay.Positive.prices (q := q') hν hf hζ ha hm hc (production hu.production hC)
      (internal hu.internal hC) hu.respects hmark
      (fun s i => hu.baseline s (layer c i))
      (fun s i => hu.consistent s (layer c i))
      (fun s i => hu.base s (layer c i))
  refine ⟨L₀,hL,n₀,hn,M,hM,?_⟩
  intro k a ha
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c from hC)
  filter_upwards [(higher hC).eventually (h k (a/c) (div_pos ha hc'))]
    with z hz L hL' P hP x hx n hn' hd
  have he : q' z.1 (-((c*z.2:ℕ):ℤ)) = q z.1 (-(z.2:ℤ)) := by
    rw [show q' z.1 = q z.1 ∘ layer c from rfl,Function.comp_apply,exact_layer hC]
  change Relay.Positive.Priced ν ψ e ξ τ ζ β (U ∘ layer c)
    (q' z.1 (-((c*z.2:ℕ):ℤ))) m L₀ n₀ k (a/c) M z.1 (c*z.2) at hz
  rw [he] at hz
  have hh := hz L hL' P hP x hx n hn' hd
  refine ⟨hh.distance,hh.positive,hh.lower,?_⟩
  have hb := hh.bound
  change testNorm k (Arm.test (a/c) k (c*z.2))
    (divisor mark U z.1 (layer c (-((c*z.2:ℕ):ℤ))) x n) ≤ _ at hb
  rwa [exact_layer hC,exact_test hC] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
