module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Fine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The raw fine sum is priced at arbitrary child positions by the current axis pair on the same physical law. -/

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

variable [Nonempty A] [MeasurableSpace A] {d : ℕ} {v : Letters A}
    (hU : Baseline U s (-(j:ℤ))) (hv : ∀ S u, Selection.Path.origin
      (U (-(j:ℤ)) S u s) = entries v S u) (hm : 2 ≤ M)
    (hr : Profile.rootCost k ≤ M) (ha : ∀ a z, |lab a z| ≤ M)

include hv hm hr ha

theorem marked_bound (he : F.ends = b.ends) (hd : Layout.level F.ratio r i = Axis.scale F d j)
    (hf : Lag.Panel.RealLeg v lab (Lag.Panel.distance F d j) M)
    (hk : (table hU (pairSites (Lag.Panel.distance F d j)) x).price
      (TreeJet.Kernel.reveal id) k 2 ≤ M^2)
    (h : Layout.Context Q N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (w : (b.outer z).support) (y : ↥(Layout.domain m j) → A) :
    testNorm k 1 (Compare.fine h hi z w lab U s x y) ≤ M^Base.markPower k (length b) := by
  obtain ⟨t,rfl⟩ := Exchange.Lift.onto (Layout.domain m j) y
  rw [Raw.fine_eq]
  let a := Raw.code b.unit (Layout.level F.ratio r i) w.val.val
  have hl : a.length ≤ length b := by
    rw [show a.length = w.val.val.length from List.length_ofFn]
    exact length_le b z w
  have hlen : Base.markPower k a.length ≤ Base.markPower k (length b) :=
    Nat.add_le_add hl (Nat.mul_le_mul_left _ hl)
  refine (Base.marked (u := a) hU hv hm hr ha ?_
    ((sites j a).restrict (fun i => t (p+i)))).trans
      (pow_le_pow_right₀ (by linarith only [hm]) hlen)
  intro l
  have hb : (a.get l).2.1 = Lag.Panel.distance F d j := by
    rw [Raw.entry]
    change Layout.height b.unit (Layout.level F.ratio r i) = _
    rw [hd]
    exact height he
  rw [← hb] at hk hf
  exact ⟨hk,hf⟩

theorem paid (he : F.ends = b.ends) (hd : Layout.level F.ratio r i = Axis.scale F d j)
    (hf : Lag.Panel.RealLeg v lab (Lag.Panel.distance F d j) M)
    (hk : (table hU (pairSites (Lag.Panel.distance F d j)) x).price
      (TreeJet.Kernel.reveal id) k 2 ≤ M^2)
    (hw : weight b ≤ M)
    (h : Layout.Context Q N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (y : ↥(Layout.domain m j) → A) :
    testNorm k 1 (Compare.raw b z (fun w => Compare.fine h hi z w lab U s x) y)
      ≤ M^(1+Base.markPower k (length b)) := by
  have hp : 0 ≤ M := by linarith only [hm]
  rw [pow_add,pow_one]
  exact Compare.combine_bound ((weight_le b z).trans hw) (pow_nonneg hp _)
    (marked_bound hU hv hm hr ha he hd hf hk h hi z) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
