module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Threshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the annulus exponent and microscopic threshold first. All later choices of accuracy, depth and magnetic price use the same free-ring tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring

open Critical NonGaussian Filter Finset Real Reference WordJet TreeJet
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

open Selection.Observation.Estimate
open TreeJet.Elevation (height)

structure Supply (w : Expense.Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) {L : ℕ} (P : Sensor A 0 L)
    {j : ℕ} (Q : Model (↥(domain m j) → A))
    (N B k : ℕ) (r η M N₁ : ℝ) : Prop where
  stage : Initial.Stage w hc β N j k L B r η Q
  stable : StableLaw K B j k r (Wedge.tolerance k) η Q
  step : ∀ {a d : ℕ} {p : Site} (u : Placed m N j a p) (v : Placed m N j d p),
    16*a ≤ d → Lag.Puncture.Trace.Segment Q k r w.δ η (actual hc β P u) (actual hc β P v)
      (2*(w.W*leg ν (height L d)/leg ν (width L*a)))
      (M*N₁*Single.price ν w.exponent (width L*a) (height L d)) M

def Supplied (hν : IsFreeBoundaryState betaChi ν) (w : Expense.Price ν m ε)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X)
    (N B L₀ s j n k : ℕ) (θ D M N₁ : ℝ) : Prop :=
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L ≥ L₀, ∀ P : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader P) →
    Repeated L P.read → Relay.Restore.Passive hc P n (TreeJet.Transfer.ring hν).choose →
    let Q := TreeJet.table (U := U) hb (domain m n) x
    Measured (S := domain m n) P ν Q → Supply w hc β P Q N B k (Arm.test θ k j) (exp (-D*j)) M N₁

set_option maxHeartbeats 2200000 in
theorem supply [Nonempty A] (hν : IsFreeBoundaryState betaChi ν)
    (hp : Production l T K U) (hi : Expense.Internal l T β U)
    (hr : Respects β K) (hc : Meet.Mixing.Interior K) :
    ∃ N₀ ≥ 2, ∃ L₀ ≥ 1, ∀ N ≥ N₀, ∀ B ≥ TreeJet.Layout.budget m N,
      ∀ C : ℕ, 1 ≤ C → ∀ {ε : ℝ} (w : Expense.Price ν m ε) {M N₁ : ℝ},
      Single.Uniform ν w.exponent N₁ → Forward ν M →
      ∀ k : ℕ, ∀ θ > (0:ℝ), ∀ D : ℝ, ∀ᶠ a in late l T,
      Supplied hν w hc β U N B L₀ a.1 a.2 (C*a.2) k θ D M N₁ := by
  obtain ⟨n,n₀,_,h⟩ := Relay.Epoch.Fixed.resolution hν
  refine ⟨max n 2,le_max_right ..,max n₀ 1,le_max_right ..,?_⟩
  intro N hN B hB C hC ε w M N₁ hU hm k θ hθ D
  have hg : Tendsto (fun a : ℕ × ℕ => C*a.2) (late l T) atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hC) late_high
  have hr' := h N ((le_max_left n 2).trans hN)
  filter_upwards [stages hp hi hr hc hC ((le_max_right n 2).trans hN) hB w k hθ D,
    hg.eventually hr',late_high.eventually (TreeJet.square_late D)] with
    a hs ht he hb x hx L hL P hP hrep hpass Q hQ
  obtain ⟨s,ht'⟩ := hs hb x hx L ((le_max_right n₀ 1).trans hL) P hP hQ
  have hn := ((le_max_left n₀ 1).trans hL).trans (show L ≤ width L by unfold width; omega)
  have he' : exp (-(((C*a.2:ℕ):ℝ)^2)) ≤ exp (-D*a.2) :=
    (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hC)) 2))).trans he
  exact ⟨s,ht',fun u v => segment s ht' hP hQ hrep hpass ht hn he' hU hm u v⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
