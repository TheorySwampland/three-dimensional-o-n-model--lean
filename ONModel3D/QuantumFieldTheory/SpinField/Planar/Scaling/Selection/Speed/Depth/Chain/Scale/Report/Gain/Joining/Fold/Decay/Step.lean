module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Represent the same fine input on the joint experiment. The defect
from ordinary prediction only sees the input up to an arbitrary constant. -/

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

open Recovery.Layer.Band.Tree (combine le_combine extract)
variable [Nonempty A] (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
  (hq : ∀ j, Lower (q j) κ)
  {W : Word A (combine M m) → Direction} {G : ℕ → Word A M → Direction}
  {mode : Bool} {J : ℕ}

def move (j : ℕ) (W : Word A (combine M m) → Direction) (f : Word A M → Direction) :=
  reverseStep (table (q j) (positive (hq j) hκ) (box (combine M m)))
    (Meet.Taylor.kernel (Meet.Terminal.support hc M)) W (f ∘ extract (le_combine M m))

def plain (j : ℕ) (f : Word A M → Direction) :=
  ordinary (table (q j) (positive (hq j) hκ) (box (combine M m)))
    (Meet.Taylor.kernel (Meet.Terminal.support hc M)) (f ∘ extract (le_combine M m))

omit [Nonempty A] in
theorem plain_layer (j : ℕ) (f : Word A M → Direction) (d : ℕ) :
    layer (plain hc hκ hq j f) d = Reverse.predict hc hκ hq M j (layer f d) := by
  funext y
  simp only [layer,plain,ordinary,Shield.average,map_sum,coeff_C_mul]
  rfl

def law (j M : ℕ) := table (q j) (positive (hq j) hκ) (box M)

def rest (j : ℕ) (mode : Bool) (f : Word A M → Direction) :=
  endpoint mode (q j) (positive (hq j) hκ) f

def fee (d : ℕ) (U : ℝ) := 2*(U+1)*reciprocal d U

omit [Nonempty A] in
theorem step_bound (hr : 0 < r) (hj : K.push (q j) = q (j+1))
    (hw : ∀ x, constantCoeff (W x) = 1)
    (hW : BoundedJet (law hκ hq j (combine M m)) (d+1) (2*(2*r)) U W)
    (hI : BoundedJet (law hκ hq j (combine M m)) (d+1) ((d+1+1)*(2*r)) U W)
    (hf : BoundedJet (law hκ hq j M) d (2*(2*r)) B (rest hκ hq j mode F)) :
    BoundedJet (law hκ hq (j+1) M) (d+1) r (fee (d+1) U * B)
      (move hc hκ hq j W F - plain hc hκ hq j F) := by
  let T := Meet.Terminal.support hc M
  let P := law hκ hq j (combine M m)
  let J := attach P (Meet.Taylor.kernel T)
  have h₀ := positive (hq j) hκ
  have h₁ := positive (hq (j+1)) hκ
  have h₂ (r : ℕ) (hr' : 0 < r) (g : Word A (combine M m) → Direction) (N : ℝ) :
      BoundedJet P (d+1) r N g → BoundedJet J (d+1) r N (g ∘ Prod.fst) :=
    (bounded_pull (input_pull P (Meet.Taylor.kernel T)) hr' _ g).mpr
  have he : ∀ z : Word A (combine M m) × Word A M, constantCoeff ((W ∘ Prod.fst) z) = 1 :=
    fun z => hw z.1
  have hu : BoundedJet J (d+1) (2*(2*r)) 1 (fun _ => 1) := by
    exact Moment.uniform _ _ zero_le_one (fun _ => by simp [testNorm,realNorm_eq])
  have hm := (h₂ _ (by positivity) _ _ hW).minus hu (by positivity)
  have hi := Marginal.Correction.project_inverse Prod.snd (by positivity : 0 < 2*r)
    he (h₂ _ (by positivity) _ _ hI)
  have hs := (bounded_pull (input_box h₀ T (Critical.Cut.box_subset (le_combine M m)))
    (by positivity : 0 < 2*(2*r)) _ (rest hκ hq j mode F)).mpr hf
  let v := if mode then average univ (law hκ hq j M).mass F else 0
  apply (bounded_pull (output_box h₀ h₁ T hj) hr _ _).mp
  unfold move plain
  rw [remainder_shift _ _ hw _ v]
  have heq : (fun x => (F ∘ extract (le_combine M m)) x-v) ∘ Prod.fst =
      rest hκ hq j mode F ∘
        (Meet.Reading.project (Critical.Cut.box_subset (le_combine M m)) ∘ Prod.fst :
          Word A (combine M m) × Word A M → Word A M) := by
    cases mode
    · funext x
      exact sub_zero _
    rfl
  rw [heq]
  exact remainder_bound Prod.snd hr he hm hi hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
