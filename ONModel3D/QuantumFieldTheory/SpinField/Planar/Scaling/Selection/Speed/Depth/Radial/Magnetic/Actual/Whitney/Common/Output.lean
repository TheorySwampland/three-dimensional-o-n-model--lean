module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Keep the same bounded response in both output laws. Its bound is independent of both panel sizes. -/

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

theorem uniform {X : Type} [Fintype X] (p : Law X) (d : ℕ)
    {B G : X → ℝ} (hB : ∀ x, |B x| ≤ 1) (hG : ∀ x, |G x| ≤ 1) :
    |WordJet.read d (Meet.Taylor.response p B G)| ≤ Finite.limit d := by
  have hb : Moment p d (4*1) B :=
    Moment.uniform p d (by norm_num) fun x => (hB _).trans (by norm_num)
  have hu := Finite.bounded hb one_pos le_rfl hG
  rw [WordJet.read]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g := fun _ => Finite.cap d) (fun i hi => ?_)).trans_eq ?_)
  · simpa only [one_pow,mul_one] using hu i (mem_range_succ_iff.mp hi)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  rfl

theorem triangle {X : Type} [Fintype X] {p : Law X} (hk : 0 < k)
    {F G Z : X → ℝ} {a b : ℝ} (h₁ : Moment p k a (F-G)) (h₂ : Moment p k b (G-Z)) :
    Moment p k (2*(a+b)) (F-Z) := by
  refine (h₁.add h₂ hk).dom fun x => le_of_eq (congrArg abs ?_)
  simp only [Pi.sub_apply]
  abel

def Holds (hp' : ∀ S x, 0 < entries p' S x) (hz : ∀ S x, 0 < entries z S x)
    (h : s ≤ N) (k : ℕ) (M C : ℝ) (F G : Word A s → ℝ) : Prop :=
  ∃ X : Word A N → ℝ, (∀ x, |X x| ≤ M) ∧
    Moment (table p' hp' (box N)) k C (X - F ∘ extract h) ∧
    Moment (table z hz (box N)) k C (X - G ∘ extract h)

def outer (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (h : s ≤ N) (H : Layers A) (d : ℕ)
    (B G : Word A (combine s m) → ℝ) (x : Word A N) : ℝ :=
  WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x)
    (energy H (combine N m) + B ∘ extract (combine_mono m h))
    (G ∘ extract (combine_mono m h)))

def capped (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (h : s ≤ N) (d : ℕ) (B G : Word A (combine s m) → ℝ) (x : Word A N) : ℝ :=
  WordJet.read d (Meet.Taylor.response (Nest.law hc hq N x) (B ∘ extract (combine_mono m h))
    (G ∘ extract (combine_mono m h)))

omit [Nonempty A] in
theorem zero (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (h : s ≤ N) (d : ℕ) (B G : Word A (combine s m) → ℝ) :
    outer hc hq h 0 d B G = capped hc hq h d B G := by
  funext x
  rw [outer,capped,show energy (0 : Layers A) (combine N m) = 0 from
    map_zero (Update.Power.extensive A (combine N m)),zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
