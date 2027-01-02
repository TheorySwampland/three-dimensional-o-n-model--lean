module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble both initial trials on the actual outer ring. Both the direct and the separated insertion have the same charge and precision bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical Filter Real Reference TreeJet WordJet NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open Fold.Density.Pairing.Ring (actual)
open Relay.Positive (Estimate divisor)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Merge (small)
open Expense (Price)
open scoped Classical Topology

attribute [local instance] Trace.Ring.finite

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m N c P B j k n₀ L d : ℕ} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {π₀ : Sensor A 0 L}
    {ρ θ τ ε M H Z R G μ ξ : ℝ}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ} {w : Price ν m ρ}
    {Q : Model (↥(domain m (c*j)) → A)}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {q : Letters A}
    {V : Word A (j^2) → Direction} {z v : Site}

set_option maxRecDepth 5000
set_option maxHeartbeats 4800000

theorem Stage.initial (a₀ : Stage w hc β N (c*j) k L B (Arm.test θ k j) (exp (-μ*j)) Q)
    (a₁ : StableLaw K B (c*j) k (Arm.test θ k j) (Wedge.tolerance k) (exp (-μ*j)) Q)
    (a₂ : Paid w c P j M Z H R τ ε G) (a₃ : Late w N (c*j) Z)
    (hμ : 0 ≤ μ) (hc' : 1 ≤ c) (hj : 8 ≤ j) (hP : 4*N+10 ≤ P)
    (hthick : width m * (32*Survey.thickness 4 ((c*j)^N)) ≤ j^(P-1))
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hθ : 0 < θ)
    (hZ : 0 ≤ Z) (hm : ∀ i a, |mark i a| ≤ Z) (hf : Expense.Marked β mark)
    (hR : 0 < R) (hpin : Pin R)
    (hcove : Covariant β (reader π₀)) (hr : Repeated L π₀.read) (hq : Measured π₀ ν Q)
    (hp : Relay.Restore.Passive hc π₀ (c*j) ξ)
    (ht : Relay.Relative.Resolution ν (c*j) N n₀ ξ) (hn : n₀ ≤ width L)
    (ha : Estimate ν mark q U s (-(j:ℤ)) x k j L d θ M) (hV : Axial.Fixed β k V)
    (hd : d ≤ width m * width m^j) (he : small P j v ≤ d)
    (hz : z ∈ domain m (c*j)) (hv : StatisticalMechanics.move (z+v) (box (j^2)) ⊆ domain m (c*j))
    (h : Placed m N (c*j) (small P j v) z) :
    let X₀ := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V) ∘ crop hv)
    (∀ D : ℕ, j^(4*N+8) ≤ D → D ≤ width m * width m^j →
      Placed m N (c*j) D (z+v) →
      Relay.Trace.Reading hc Q π₀ N k D (z+v) (exp (H*j)) (exp (-(μ+θ)*j))
        (exp (ε/4*j)) X₀) →
    let b := divisor mark U s (-(j:ℤ)) x d
    let W := exp (ε*j) * (leg ν (width L*small P j v) / leg ν (width L*d))
    Predictions Q (actual hc β π₀ h) k (Arm.test θ k j) (exp (-μ*j)) (exp (G*j))
      W (W * ((max ‖v‖ 1)^3)⁻¹) (fun i a => Exchange.Lift.read mark b i (a ⟨z,hz⟩)) X₀ := by
  intro X₀ hread b W
  let Y := actual hc β π₀ h
  let F := fun i (a : ↥(domain m (c*j)) → A) => Exchange.Lift.read mark b i (a ⟨z,hz⟩)
  have h₁ : j ≤ c*j := Nat.le_mul_of_pos_left _ hc'
  have h₂ : d ≤ width m * width m^(c*j) :=
    hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) h₁))
  obtain ⟨g,hg,hg',hw⟩ := a₀.magnetic h hz hM h₂ hf hZ hm a₃ ha
  have ht₀ : Trace.Trial Q k (Arm.test θ k j) (exp (-μ*j)) Y F g (exp (G*j)) :=
    Trace.Trial.raise ⟨hg,hg'⟩ a₀.tolerance a₂.alone
  have hw₀ (i) : Y.charge.mass k (Arm.test θ k j) (g i) ≤ W :=
    (Y.charge.mean_bound (hw i)).trans (mul_le_mul_of_nonneg_right a₂.ordinary
      (div_nonneg (leg_pos w.growth.free _).le (leg_pos w.growth.free _).le))
  have h₃ : 0 < max ‖v‖ 1 := zero_lt_one.trans_le (le_max_right ..)
  rcases le_total ‖v‖ ((j:ℝ)^P) with hclose | hfar
  · obtain ⟨hsize,hscale,hinside⟩ := close_scale (by omega : 1 ≤ j) (by omega : 2 ≤ P) hclose
    have he' : exp (-μ*j) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (Nat.cast_nonneg _))
    obtain ⟨f,hf₀,hf₁⟩ := a₀.elementary h hz a₁ he' h₁ hθ (exp_pos (τ*j)).le hv
      hinside hf hZ hm b hV
    have hfee : 3*(Z*testNorm k (Arm.test θ k j) b*(6*exp (τ*j))) ≤ exp (G*j) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (divisor_bound w h.positive a₀.level hM h₂ ha) hZ)
        (by positivity : (0:ℝ) ≤ 6*exp (τ*j))) (by norm_num : (0:ℝ) ≤ 3)).trans a₂.near
    refine ⟨g,f,ht₀,Trace.Trial.raise ⟨hf₀,hf₁⟩ a₀.tolerance hfee,hw₀,fun i => ?_⟩
    exact (Y.charge.mean_bound (hf₁ i).bound).trans
      (a₂.short hM hZ a₀.level (by have := h.room.minimum; omega) ha hsize h₃ hscale)
  obtain ⟨D,hD,hD₁,hD₂,hD₃,e⟩ := distant_scale hj hP hthick h hfar
  obtain ⟨f,hf₀,hf₁,hf₂⟩ := a₀.magnetic e.home hz hM h₂ hf hZ hm a₃ ha
  obtain ⟨u,hu₀,hu₁,hu₂⟩ := a₀.scalar e.side hcove hθ hH
    (centered (clipped hV _) hv Q) (hread D hD (hD₁.trans (he.trans hd)) e.side)
  have h₄ : 0 ≤ 2*M*exp (3*ρ*((c*j:ℕ):ℝ))*(leg ν (width L*D)/leg ν (width L*d)) :=
    mul_nonneg (by positivity) (div_nonneg (leg_pos w.growth.free _).le
      (leg_pos w.growth.free _).le)
  obtain ⟨o,ho₀,ho₁,ho₂⟩ := a₀.joint (X := F) h e hq hr hp ht hn hR hpin hf₀ hu₀
    hf₁ hu₁ h₄ hf₂ hu₂
  refine ⟨g,o,ht₀,Trace.Trial.raise ⟨ho₀,ho₁⟩ a₀.tolerance a₂.together,hw₀,fun i => ?_⟩
  have h₅ : max ‖v‖ 1 ≤ ((width m * width m^j:ℕ):ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr (he.trans hd))
    rw [small,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max]
    have h₆ := (one_le_pow₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ j) : (1:ℝ) ≤ j) (n := P))
    rw [Nat.cast_pow]
    exact (max_le_max (Nat.le_ceil _) h₆).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact (ho₂ i).trans (a₂.long hM hR.le L d (by have := e.home.room.minimum; omega)
    hD₁ hD₂ h₃ hD₃ h₅)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
