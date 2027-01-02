module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Resources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Calibrate the two direct predictions on a single auxiliary ring.
The separate trials only require the individual physical projections.
The stronger comparison is invoked on the long sections alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open Exchange
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m k s j P L : ℕ} {n : ℤ} {x : X}
    {ν : State} {α C H M Z e B D ε χ : ℝ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {v v' : Letters A} {a b : Signal.Mark} {ρ : Spacing} {p : Exchange.Cost.Rate k}
    {w : Expense.Price ν m p.high} {G : Prop}

local notation "d" => TreeJet.Layout.diameter ρ b
local notation "S" => box (Survey.extentBox m j)
local notation "u₁" => divisor lab U s n x (Prod.fst (Prod.snd b))
local notation "u₀" => divisor lab U s (n+1) x (Prod.fst (Prod.snd a))

set_option maxHeartbeats 2400000 in
theorem trial (z : Exchange.Relay.Location m j d a b)
    (hc : Meet.Mixing.Interior K) (hb : Baseline U s n) (hq : Baseline U s (n+1))
    (hu : Consistent U s n) (hu' : Consistent U s (n+1))
    (he : ∀ T, Profile.base ∘ Profile.test U s n («S» := T) = mean v T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (n+1) («S» := T) = mean v' T)
    (hR : a.2.1 ≤ width m * width m^(j-1))
    (ha : Growth ν α C) (hM : 0 ≤ M) (hH : 0 < H) (hrel : Exchange.Cost.Relative ν H)
    (hm : Expense.Marked β lab) (hZ : 1 ≤ Z) (hz : ∀ i z, |lab i z| ≤ Z)
    (hcap : Expense.exponent C M (2*Z) m ≤ p.cap)
    (ht : Terms p j P Z (Exchange.Cost.ratio C H M ρ) e B D ε χ)
    (hproj : Exchange.Window.Project hc β p w Z e j) (hl : w.Late j Z)
    (hw : Expense.Stage w hc β j k L (p.r j) (p.τ j) (table hb S x))
    (hctx : Exchange.Window.Resources K p j hb x)
    (hs : Exchange.Assembly.Sign K (table hb S x) lab a.2.1 u₁ u₀)
    (hp : Estimate ν lab v' U s (n+1) x k (j-1) (combine m L) a.2.1 p.high M)
    (hp' : Estimate ν lab v U s n x k j L b.2.1 p.high M)
    (hg : G → exp (log (width m)/2*j) ≤ d)
    (Y : Signal.Mark → ℕ × Finset Site) (i : Fin 2) :
    Trials G ht.budget.late.bounds (table hb S x) (z.place.read hc)
      (Expense.pointKernel A ⟨b.1,z.place.point⟩)
      (Entry.sample K (0,{a.1}) (z.actual hc).letter.within)
      ↑(TreeJet.Layout.outer m j d b.1) (Lift.read lab u₁ i)
      (Lift.at_site a.1 (Lift.read lab u₀ i)) := by
  cases j with
  | zero => have := z.place.positive; omega
  | succ j =>
    obtain ⟨hr₀,hr₁,hf₀,hf₁⟩ := Exchange.Relay.factors (ρ := ρ) K Y Y z hR
      ha hM hw.level hZ hH hrel hcap ht.budget.late ht.allowance hu hu' he he' hp hp'
    rw [divisor_eq hu] at hf₁ hr₁
    rw [divisor_eq hu'] at hf₀ hr₀
    let q := ht.budget.late.bounds
    have hx (u : Direction) (h : testNorm k q.r u * Z ≤ q.M) (z : A) :
        testNorm k q.s (Lift.read lab u i z) ≤ q.M := by
      refine (Exchange.reduce q.small q.order _ _).trans ?_
      exact (Lift.price hz le_rfl (zero_le_one.trans hZ) i z).trans ((mul_comm ..).trans_le h)
    refine ⟨hx _ hf₁.raw,fun z => hx _ hf₀.raw (z ⟨a.1,mem_singleton_self _⟩),
      Exchange.Relay.arm (q := q) z hc hw hl hm (zero_le_one.trans hZ) hz hf₀ hf₁ i,?_⟩
    intro hg'
    have h₀ : (0:Site) ∈ box (Survey.extentBox m (j+1)) := mem_box_norm.mpr
      (by rw [norm_zero]; positivity)
    have h₁ : Survey.axis a.2.1 ∈ box (Survey.extentBox m (j+1)) := by
      rw [mem_box_norm,Magnet.norm_axis]
      exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ z.place.room.base.le).trans
        (z.distance.lower.trans (z.size.trans (Nat.mul_le_mul_right _ (by omega)))))
    have hs' := hs
    rw [← divisor_eq hu K Y lab x b,← divisor_eq hu' K Y lab x a] at hs'
    have hh := Exchange.Relay.station (q := q) (Y := Y) (Y' := Y) (w := w)
      hb hq z hc hu hu' hw.respects hm hw.symmetric hctx.advance (TreeJet.Layout.window_le m 1
        z.place.positive) h₀ h₁ hctx.shift hZ hz q.error ht.cost ht.precision
        hr₀.positive hr₁.positive hs' (by rw [divisor_eq hu']; exact hf₀)
        (by rw [divisor_eq hu]; exact hf₁) (hproj L _ hw hctx.stable) (hg hg') ht.cover
        hctx.stable hctx.light i
    rw [divisor_eq hu,divisor_eq hu'] at hh
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
