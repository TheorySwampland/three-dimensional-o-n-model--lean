module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore unit mass to a moved perturbation and compare the original readings on every bounded cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

open Filter Finset Reference UniqueCFT.Report MeasureTheory
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Meet.Taylor (table)
open Reverse (Row Test normAt normAt_bound normAt_nonneg Cost mass mass_nonneg)
open Update (Layers posterior average average_apply)
open Update.Clip (order reach gap)
open Actual.Update.Dual (reading Priced)
open Actual.Update.Ring (input Step Physical)
open Meet (PositiveScale)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d n N S s k a j r : ℕ} {K : Channel (width m) A}
    {D δ η y C B : ℝ} {ν : ProbabilityMeasure Ω}
    {p q z p' : Letters A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ L x, 0 < entries p L x} {hq : ∀ L x, 0 < entries q L x}
    {hp' : ∀ L x, 0 < entries p' L x} {hz : ∀ L x, 0 < entries z L x}
    {P H : Layers A} {F G U V : Reverse.Row A S}

def total (hp : ∀ L x, 0 < entries p L x) (F : Reverse.Row A S) := average hp S + F

def Near (F G : Reverse.Row A S) (a : ℕ) (D : ℝ) : Prop :=
  ∀ n (hn : n ≤ S) (f : Test A n), (∀ x, |f x| ≤ 1) →
    |F (Reverse.lift hn f) - G (Reverse.lift hn f)| ≤ D*(1+(n:ℝ))^a

omit [Nonempty A] in
theorem one (hp : ∀ L x, 0 < entries p L x) (h : Cost p k a D F) : total hp F 1 = 1 := by
  rw [total,LinearMap.add_apply,h.zero,add_zero,average_apply]
  exact Law.mean_const _ 1

omit [Nonempty A] in
theorem cost (hp : ∀ L x, 0 < entries p L x) (hk : 0 < k) (h : Cost p k a 1 F) :
    Update.Dual.Priced p k a 2 (total hp F) := by
  have hu := Update.Clip.raise (Update.Power.average_priced hp S hk)
    zero_le_one le_rfl (Nat.zero_le a) le_rfl
  intro n hn f
  rw [total,LinearMap.add_apply]
  exact (abs_add_le ..).trans ((add_le_add (hu n hn f) (h.bound n hn f)).trans_eq (by ring))

omit [Nonempty A] in
theorem near [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    (h : Dual.Accurate hp hq G F a D) :
    Near (total hq G) (total hp F) a D := by
  intro n hn f hf
  rw [total,total,LinearMap.add_apply,LinearMap.add_apply,Update.Clip.average_lift,
    Update.Clip.average_lift]
  exact (le_of_eq (congrArg abs (by ring :
    average hq n f + G (Reverse.lift hn f) - (average hp n f + F (Reverse.lift hn f)) =
      G (Reverse.lift hn f) - (F (Reverse.lift hn f) + average hp n f - average hq n f)))).trans
    (h n hn f hf)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Near.scale (h : Near F G a D) (hC : 0 < C)
    (hn : n ≤ S) {f : Test A n} (hf : ∀ x, |f x| ≤ C) :
    |F (Reverse.lift hn f) - G (Reverse.lift hn f)| ≤ C*(D*(1+(n:ℝ))^a) := by
  have hu := h n hn (C⁻¹ • f) (fun x => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC,mul_one]
    exact hf _)
  rwa [map_smul,map_smul,map_smul,← smul_sub,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
