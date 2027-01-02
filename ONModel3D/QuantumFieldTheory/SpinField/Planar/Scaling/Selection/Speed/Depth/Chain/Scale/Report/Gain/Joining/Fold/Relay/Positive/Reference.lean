module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Lower
import Mathlib.Tactic.Positivity

/-! Uniform prices on all the retained layers. The scalar mass
constant and the two lower thresholds precede the coefficient order
and the desired test radius. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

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

def Priced (ν : State) (ψ : RealTest) (e : Tag.Gain) (ξ τ ζ : ℝ)
    (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (U : ℤ → Expansion ℕ (A × Tag.Bits) X) (v : Letters (A × Tag.Bits))
    (m L₀ n₀ k : ℕ) (a M : ℝ) (s j : ℕ) : Prop :=
  ∀ L ≥ L₀, ∀ P : Sensor (A × Tag.Bits) 0 L,
    Exchange.Reads ν ψ e ξ τ β P v →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ n₀, Distance m j n →
      Estimate ν (fun i z => ζ * Tag.mark i z) v U s (-(j:ℤ)) x k j L n a M

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem prices (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (ha : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (hp : Production l N K U) (hi : Expense.Internal l N β U)
    (hr : Respects β K) (hmark : Expense.Marked β mark)
    (hbase : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (hq : ∀ s t T, Profile.base ∘ Profile.test U s t (S := T) = mean (q s t) T) :
    ∃ L₀ ≥ 1, ∃ n₀ ≥ 1, ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late l N,
      Priced ν ψ e ξ τ ζ β U (q z.1 (-(z.2:ℤ))) m L₀ n₀ k a M z.1 z.2 := by
  obtain ⟨L₀,hL₀,n₀,hn₀,M,hM,hpair⟩ := lower hν hf hζ
  refine ⟨L₀,hL₀,n₀,hn₀,M,hM,?_⟩
  intro k a hₐ
  obtain ⟨D,hD,hupper⟩ := Expense.marker_bound mark
  obtain ⟨v⟩ := Expense.price ha hm (div_pos (Leaf.rootRate_pos k hₐ) (by norm_num : (0:ℝ) < 10))
  have hd := later_iff.mpr (Expense.depth v hp hc hi hr 1 k 1 M D)
  filter_upwards [hd,late_high.eventually (Leaf.inverse_root k hₐ (le_refl (1:ℝ)))]
    with z hz hroot L hl P hP x hx n hn h
  exact h.price hz hM hD hupper hmark (hbase _ _) (hco _ _) (hq _ _)
    (hL₀.trans hl) P hP.covariant hP.draw hx (hpair hl hP _ hn) hroot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
