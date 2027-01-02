module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform transfer and internal color invariance on the enlarged domain. The magnetic price exponent and the coefficient radius can be chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)
open Relay.Layout (Placed domain)
open Lag.Puncture
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {β : Group3 →* Equiv.Perm A} {m C N B : ℕ} {K : Channel (width m) A}
    {ν : State} {ε θ : ℝ} {l : Filter ℕ} {T : ℕ → ℕ}

set_option maxHeartbeats 1800000

def Ready (w : Expense.Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X)
    (N B s j n k : ℕ) (θ M : ℝ) : Prop :=
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L ≥ 1, ∀ P : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader P) →
    let Q := TreeJet.table (U := U) hb (domain m n) x
    Measured (S := domain m n) P ν Q →
      Initial.Stage w hc β N n k L B (Arm.test θ k j) (exp (-M*j)) Q ∧
      StableLaw K B n k (Arm.test θ k j) (Wedge.tolerance k) (exp (-M*j)) Q

theorem stages (hp : Production l T K U) (hi : Expense.Internal l T β U)
    (hr : Respects β K) (hc : Meet.Mixing.Interior K)
    (hC : 1 ≤ C) (hN : 2 ≤ N) (hB : TreeJet.Layout.budget m N ≤ B)
    (w : Expense.Price ν m ε) (k : ℕ) (hθ : 0 < θ) (M : ℝ) :
    ∀ᶠ a in late l T, Ready w hc β U N B a.1 a.2 (C*a.2) k θ M := by
  filter_upwards [Lag.Endcap.Domain.transferable hp hC B k hθ w.tolerance w.small M,
    Lag.Endcap.Domain.stable hp hC B k hθ (Wedge.tolerance_pos k) M,Outward.internal hi C B k]
    with a ht hs hu hb x hx L hL P hP Q hQ
  have hd := Relay.Layout.domain_bound (j := C*a.2) hB
  refine ⟨⟨hN,hL,(exp_pos _).le,hB,⟨P,hP,hQ⟩,hr,hu hb x hx _ hd,?_⟩,?_⟩
  · intro I J _ _ t H u hv P₀ V ho
    exact ht hb x hx (domain m (C*a.2)) ho
  intro I _ P₀ n hn hP₀
  exact hs hb x hx _ hd hn hP₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
