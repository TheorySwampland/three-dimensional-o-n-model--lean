module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
import Mathlib.Tactic.Positivity

/-! The sensor and the signed expansion are measured at the same
layer. Reuse ordinary single-mark prices for both true reference pairs
without charging for the number of other cuts on the arm. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Meet.Mixing (mean)
open Survey (shell thickness Index referenceMass)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {s j m k L n : ℕ} {α H ζ ξ τ : ℝ}

structure Estimate (ν : State) (mark : Fin 2 → A → ℝ) (q : Letters A)
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (t : ℤ) (x : X)
    (k j L n : ℕ) (a M : ℝ) : Prop where
  distance : 0 < n
  positive : 0 < cash mark q n
  lower : Equator.Window.Ramp.Budget.Plan.Scale.leg ν (n*width L) ≤
    M*√(cash mark q n)*Equator.Window.Ramp.Budget.Plan.Scale.leg ν L
  bound : testNorm k (Arm.test a k j) (divisor mark U s t x n) ≤ 2*(√(cash mark q n))⁻¹

variable [Nonempty A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 2200000 in
theorem invoices (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (ha : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (hp : Production l N K U) (hi : Expense.Internal l N β U)
    (hr : Respects β K) (hmark : Expense.Marked β mark)
    (hbase : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (hq : ∀ s t T, Profile.base ∘ Profile.test U s t (S := T) = mean (q s t) T)
    (hbd : ∀ i T y, Meet.BoundedCoeff l (U i T y)) :
    ∃ L₀ ≥ 1, ∃ M ≥ (1:ℝ), ∀ k : ℕ, ∀ a > (0:ℝ), ∀ᶠ z in late l N,
      ∀ L ≥ L₀, ∀ P : Sensor (A × Tag.Bits) 0 L,
      Exchange.Reads ν ψ e ξ τ β P (q z.1 (-(z.2:ℤ))) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n, Range m z.2 n →
        Estimate ν mark (q z.1 (-(z.2:ℤ))) U z.1 (-(z.2:ℤ)) x k z.2 L n a M := by
  obtain ⟨L₀,hL₀,M,hM,hpair⟩ := Magnet.source_pair hν Current.bounded_twist hf hm
    (by decide : 8 ≤ 16) hζ 0 K
  refine ⟨L₀,hL₀,M,hM,?_⟩
  intro k a hₐ
  obtain ⟨D,hD,hI⟩ := Expense.interval ha hm hc hM hp hi hr hmark hbase hco hq hbd
    16 (k+1) 1 (Leaf.rootRate_pos k hₐ)
  have hw : ∀ᶠ z in late l N, z.2 ≤ N z.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  filter_upwards [late_stage.eventually hI,late_high.eventually hpair,
    late_high.eventually (record hm hc),late_high.eventually (Leaf.inverse_root k hₐ hD),hw]
    with z hs hy hh' hroot hj L hl P hP x hx n hn
  rcases z with ⟨s,j⟩
  have h := hh' n hn
  let w : List Signal.Mark := [(0,n,0)]
  let y : Index w := ⟨0,by simp [w]⟩
  have hy' := hy P hl hP.admissible h.parcel
  rw [hP.draw] at hy'
  have he := hs j hj L (hL₀.trans hl) P hP.covariant hP.draw w h hy' x hx
  have hn' := Leaf.normalizer_bound (hco s _) (by decide : 1 ≠ (0:ℕ)) he hroot y
  rw [divisor_eq (hco s _),measured_pair (hco s _) (hq s _)] at hn'
  have hs' := hy' y
  rw [reference (hco s _) (hq s _)] at hs'
  refine ⟨h.distance y,?_,hs',hn'⟩
  have hv := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((leg_pos hν _).trans_le hs') (leg_pos hν L).le) (zero_le_one.trans hM)
  exact Real.sqrt_pos.mp hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
