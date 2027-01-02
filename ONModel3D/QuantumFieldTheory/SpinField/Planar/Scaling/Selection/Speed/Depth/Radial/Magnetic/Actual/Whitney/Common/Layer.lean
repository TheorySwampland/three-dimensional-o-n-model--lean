module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Slow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Obtain the small energy budgets for the physical tilt and the added trial on the two nested panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common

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

open Nest (law total response localValue)
open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}

open Scope (Panel)
open Meet (PositiveScale)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)

variable {T : Type} {l : Filter T} {a : T → ℝ} {S : T → ℕ}

omit [Nonempty A] in
theorem energy_budget (hy : PositiveScale l a) (hs : Panel l a S)
    (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ {p : Letters A} (hp : ∀ S x, 0 < entries p S x),
      Homogeneous p → ∀ {H : Layers A}, Decays p k δ (a i^3) H →
      Moment (table p hp (box (S i))) k (a i) (energy H (S i)) := by
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,Bounds.small_energy hy hs
    (by decide : 2 < 3)] with i hi hu hb p hp hh H hH
  exact (energy_price hp hh hk hδ (pow_pos hi 3) hH (S i)).mono (hb.trans (pow_le_of_le_one hi.le hu (by decide : (2:ℕ) ≠ 0)))

omit [Nonempty A] in
theorem energy_weak (hy : PositiveScale l a) (hs : Panel l a S)
    (hk : 1 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ {p : Letters A} (hp : ∀ S x, 0 < entries p S x),
      Homogeneous p → ∀ {H : Layers A}, Decays p (2*k) δ (a i^3) H →
      Moment (table p hp (box (S i))) k (a i) (energy H (S i)) := by
  filter_upwards [energy_budget (A := A) hy hs (Nat.le_mul_of_pos_right 2 hk) hδ]
    with i hi p hp hh H hH
  rw [moment_iff hp hk]
  exact (Reverse.normAt_mono _ (Nat.le_mul_of_pos_left _ two_pos) _).trans
    ((moment_iff hp (by omega : 0 < 2*k) _).mp (hi hp hh hH))

omit [Nonempty A] in
theorem tiny_field (hy : 0 < y) (hu : 4*y ≤ 1)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hV : Decays p k δ (y^5) V) (hk : 0 < k) :
    Decays p k δ (y^3) V ∧ Decays q k δ (y^3) (sharpen p q V) := by
  have h' : y ≤ 1 := by linarith only [hu]
  refine ⟨hV.mono le_rfl le_rfl (pow_le_pow_of_le_one hy.le h' (by decide)),
    (sharpen_decays hp hq hk hV).mono le_rfl le_rfl ?_⟩
  rw [show 5 = 2+3 from rfl,pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hy.le _) (by linarith only [hu,hy,pow_le_of_le_one hy.le h' (by decide : (2:ℕ) ≠ 0)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
