module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift a colored magnetic input and a scalar prediction from the two separated reports to the same outer report. Use the scalar price at its own center and the uniform magnetic bound only on the hidden side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical hiding halfTurn
open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Layout (Placed domain)
open Expense (Price Colored Commutes action)
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m L N j d a k B : ℕ} {K : Channel (width m) A}
    {p : Site} {ε γ η M Z : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {w : Price ν m ε} {hc : Meet.Mixing.Interior K}

open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Letter.Restart (Repeated)

variable [Nonempty A] {D H W τ : ℝ} {v : Site} {n₀ : ℕ} {π₀ : Sensor A 0 L}
    {X : Fin 2 → (↥(domain m j) → A) → Direction} {V : (↥(domain m j) → A) → Direction}
    {f : Fin 2 → Expense.Report A m (j^N) a p → Direction}
    {g : Expense.Report A m (j^N) a (p+v) → Direction}

set_option maxHeartbeats 2100000 in
theorem Stage.joint (s : Stage w hc β N j k L B γ η Q)
    (h : Placed m N j d p) (e : Separation m N j a d p v)
    (hQ : Measured π₀ ν Q) (hr : Repeated L π₀.read)
    (hp : Relay.Restore.Passive hc π₀ j τ)
    (ht : Relay.Relative.Resolution ν j N n₀ τ) (hn : n₀ ≤ width L)
    (hH : 0 < H) (hcut : Pin H)
    (hf : Colored (action β (TreeJet.Layout.report m (j^N) a p).2) k f)
    (hg : ∀ z : Group3, z.1 = 1 → ∀ y, Expense.Same k
      (g (action β (TreeJet.Layout.report m (j^N) a (p+v)).2 z y)) (g y))
    (hx : ∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) a p) (e.home.sample hc)
      (X i) (f i) D (η*D))
    (hv : Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) a (p+v)) (e.side.sample hc)
      V g Z (η*Z))
    (hM : 0 ≤ M) (hb : ∀ i z, testNorm k γ (f i z) ≤ M)
    (hm : ((e.side.sample hc).reference π₀ (center 0 L (p+v)) (width L*a) (width L*a)).mass
      k γ g ≤ W) :
    ∃ u : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k u ∧
      (∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        (X i * V) (u i) (3*(D*Z)) (η*(3*(D*Z)))) ∧
      ∀ i, ((h.sample hc).reference π₀ (center 0 L p) (width L*d) (width L*d)).mass k γ (u i) ≤
        3*(M*(H*W+exp (-((j:ℝ)^2))*Z)) := by
  let R := e.home.sample hc
  let T := e.side.sample hc
  let Y := h.sample hc
  let u := fun i => Q.predict Y (R.join T) k γ w.δ (fun z => f i z.1*g z.2)
  have h₁ : ∀ z : Group3, z.1 = 1 → Commutes R (action β (domain m j) z)
      (action β (TreeJet.Layout.report m (j^N) a p).2 z) :=
    fun _ hz => Expense.sample_action s.respects hz _
  have h₂ : ∀ z : Group3, z.1 = 1 → Commutes T (action β (domain m j) z)
      (action β (TreeJet.Layout.report m (j^N) a (p+v)).2 z) :=
    fun _ hz => Expense.sample_action s.respects hz _
  refine ⟨u,(product_color hf hg).step s.symmetric
    (fun _ hz => Expense.sample_action s.respects hz _)
    (fun z hz => (h₁ z hz).join (h₂ z hz)) γ w.δ,?_,?_⟩
  · intro i
    exact (product_prediction (hx i) hv e.disjoint
      (Set.Subset.trans e.inner (coe_subset.mpr Relay.Layout.nested))
      (e.passage h hc s.budget s.transfer) w.tolerance.le w.small s.tolerance).mono
      (Set.Subset.refl _) le_rfl (by apply le_of_eq; ring)
  intro i
  have h₃ : 1 ≤ width L*a := Nat.mul_pos (Block.width_pos _)
    (by have := e.side.room.minimum; omega)
  have h₄ : 0 < width L*d := Nat.mul_pos (Block.width_pos _)
    (by have := h.room.minimum; omega)
  have he := e.residual h hc hQ hr hp ht hn
  refine (measured_product (R := R) hH hcut h₃ h₄ (e.free L)
    (e.side.housed hc π₀ (by omega)) he w.tolerance.le w.small hM (hb i)
    hv.link.left.nonneg hv.bound).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm hH.le) le_rfl) hM) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
