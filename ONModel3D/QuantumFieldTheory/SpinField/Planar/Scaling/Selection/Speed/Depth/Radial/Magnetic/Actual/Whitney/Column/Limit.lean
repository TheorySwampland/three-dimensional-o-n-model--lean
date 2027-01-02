module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Decay
import Mathlib.Tactic.Positivity

/-! Pass the bounded two-law readings to the sums of the true uncentered columns, preserving the marked direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Reverse (normAt)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}
    {F G : Layers A} {f g : Word A s → ℝ}

open Scope (Panel pay)
open Meet (PositiveScale)
open Meet.Taylor (slow_const slow_add slow_pow)

variable {I : Type} {l : Filter I} {a : I → ℝ} {S R : I → ℕ}
    {i j b : ℕ}

theorem limit (hy : PositiveScale l a) (hs : Panel l a S) (hr : Panel l a R)
    (h : ∀ i, S i ≤ R i) (hk : 2 ≤ k)
    (hδ : 0 < δ) (hD : 0 < D)
    {p p' q q' : I → Letters A}
    (hp : ∀ i L x, 0 < entries (p i) L x) (hp' : ∀ i L x, 0 < entries (p' i) L x)
    (hq : ∀ i L x, 0 < entries (q i) L x) (hq' : ∀ i L x, 0 < entries (q' i) L x)
    (hne : Bounds.Near l a p' q') (d n : ℕ) :
    ∀ᶠ i in l, ∀ H P U W : Layers A,
    Decays (p' i) (2*k) δ D (finite hc (hp i) d P U) →
    Decays (q' i) (2*k) δ D (finite hc (hq i) d H W) →
    Common.Holds (hp' i) (hq' i) (h i) k (Finite.limit (d-1)) (a i^(n+1))
      (value hc (hp i) d P U (S i)) (value hc (hq i) d H W (S i)) →
    NormLE (q' i) k (a i^n)
      (summed (q' i) (sharpen (p' i) (q' i) (finite hc (hp i) d P U)) -
        summed (q' i) (finite hc (hq i) d H W)) := by
  have ht := gate_price hy hr hp' hq' hne hk hδ (zero_le_one.trans (Finite.limit_one (d-1))) D (n+1)
  filter_upwards [ht,tail_price hy hs hδ hD.le (n+1),
    tail_price hy hr hδ (by positivity : 0 ≤ 2*D) (n+1),
    pay hy (slow_const hy 14) (Nat.lt_succ_self n)]
    with i hi hs' hr' hc' H P U W h₁ h₂ he
  have hf := h₁.mono (by omega : k ≤ 2*k) le_rfl le_rfl
  have hg := h₂.mono (by omega : k ≤ 2*k) le_rfl le_rfl
  exact (point hk hδ (approximate hδ hk hf hs') (approximate hδ hk hg hs')
    hf he hr' (hi.1 _ h₁) hi.2).mono hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
