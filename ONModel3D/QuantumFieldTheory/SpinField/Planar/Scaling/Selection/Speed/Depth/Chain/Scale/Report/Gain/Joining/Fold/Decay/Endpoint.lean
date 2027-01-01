module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Coefficient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal test and the test centered by the true mean share
one notation. Their coefficient maps are linear over the real numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

def endpoint (b : Bool) (p : Letters A) (hp : ∀ S x, 0 < entries p S x)
    (F : Word A M → Direction) (x : Word A M) :=
  if b then F x - average univ (table p hp (box M)).mass F else F x

def output (b : Bool) (p : Letters A) (M : ℕ) : Module.End ℝ (Test A M) :=
  if b then erase p M else LinearMap.id

theorem endpoint_layer (b : Bool) (F : Word A M → Direction) (i : ℕ) :
    layer (endpoint b p hp F) i = output b p M (layer F i) := by
  cases b
  · rfl
  funext x
  change coeff i (F x-average univ (table p hp (box M)).mass F) =
    coeff i (F x)-Meet.Mixing.mean p (box M) (layer F i)
  rw [map_sub]
  simp only [Shield.average,map_sum,coeff_C_mul]
  rfl

def ordinary {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    (f : X → Direction) (y : Y) :=
  average univ (p.posterior K y).mass f

section
variable {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {W : X → Direction}

theorem ordinary_lift (f : X → Direction) :
    project univ (attach p K).mass Prod.snd (f ∘ Prod.fst) =
      ordinary p K f ∘ Prod.snd := by
  funext z
  exact given_output p K (f ∘ Prod.fst) z

theorem remainder_shift (hw : ∀ x, constantCoeff (W x) = 1) (f : X → Direction)
    (v : Direction) :
    (reverseStep p K W f - ordinary p K f) ∘ Prod.snd =
      remainder (attach p K) Prod.snd (W ∘ Prod.fst) ((fun x => f x-v) ∘ Prod.fst) := by
  have h : ∀ z : X × Y, constantCoeff ((W ∘ Prod.fst) z) = 1 := fun z => hw z.1
  have he := innovation_eq (attach p K) Prod.snd
    (W := W ∘ Prod.fst) h ((fun x => f x-v) ∘ Prod.fst)
  have ho : conditional (attach p K).mass Prod.snd (W ∘ Prod.fst) (f ∘ Prod.fst) =
      reverseStep p K W f ∘ Prod.snd := reverse_lift p K W f
  have hu : project univ (attach p K).mass Prod.snd (fun _ => v) = fun _ => v := by
    funext z
    rw [project_eq]
    simp only [← sum_mul,← map_sum,full_mass (attach p K).positive,map_one,one_mul]
  funext z
  have hi := congrFun he z
  change conditional (attach p K).mass Prod.snd (W ∘ Prod.fst)
      (fun y => (f ∘ Prod.fst) y-v) z =
    project univ (attach p K).mass Prod.snd (fun y => (f ∘ Prod.fst) y-v) z + _ at hi
  rw [conditional_sub _ _ _ _ (fun _ => v),conditional_const _ _ h,ho,project_sub,
    hu,ordinary_lift] at hi
  change (reverseStep p K W f ∘ Prod.snd) z - (ordinary p K f ∘ Prod.snd) z = _
  linear_combination hi

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
