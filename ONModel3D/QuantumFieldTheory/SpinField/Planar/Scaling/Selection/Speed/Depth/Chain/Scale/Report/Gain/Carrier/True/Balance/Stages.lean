module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Screening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Regular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical estimates along all the stages give both screening
and localization before taking the schedule average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Recovery.Letter (Sensor)
open Tier (duo coarse)
open Real (exp)
local notation "Ω" => SpinConfiguration 2

variable {m n N s L : ℕ} {κ δ d D : ℝ} {ν : ProbabilityMeasure Ω} {P : Sensor F 0 L}

def InteriorControl (ν : ProbabilityMeasure Ω) (κ δ d D : ℝ) : Prop :=
  ∀ {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
    {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}, Regular P K κ δ → Stable ν P K d D

theorem LocalEntries.prepend {p : Law (Word F N)} {J : F → Law C} {K : C → Law U}
    {G : Book C U} {E : ℝ} (hx : LocalEntries (page J) p J d D)
    (hy : LocalEntries G (p.bind (batch J)) K d E) :
    LocalEntries (Balance.prepend J G) p (extendBy J K) d (D+E) := by
  intro s v W hw S
  let f := fun x => |insertion (page J) p (box N) v S x - insertion (page J) p W v S x|
  let q := p.bind (batch J)
  let g := fun x => |insertion G q (box N) v S x - insertion G q W v S x|
  have he (x : Word (F × C × U) N) :
      |insertion (Balance.prepend J G) p (box N) v S x -
        insertion (Balance.prepend J G) p W v S x| ≤ f (front x) + g (Prod.snd ∘ x) := by
    simp only [insertion,insertCost,f,g,q,Balance.prepend,Pi.add_apply]
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
    ring
  refine ((tape p (extendBy J K)).mean_mono he).trans ?_
  rw [Law.mean_add,(front_image p J K).mean f,(tail_image p J K).mean g,add_mul]
  exact add_le_add (hx hw S) (hy hw S)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.restricted (t : Track A r K b G) (p : Law (↥V → F)) (x : ↥V → F × U) :
    Restricted (G V p x) := by
  intro W S T h
  induction t with
  | last K => exact page_mask K p x h
  | next K _ ih =>
    simp only [prepend,Pi.add_apply]
    exact congrArg₂ (· + ·) (page_mask K p (front x) h) (ih _ _)

theorem Track.controls (t : Track A r K b G) (hc : InteriorControl ν κ δ d D)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hp : Consistent ν P) (hr : Suitable r P κ δ) (N : ℕ) :
    LocalEntries G (field ν P (box N)) K d (r.length*(2*D)) ∧
      ∀ μ : Schedule, routeScreen μ N d (2*D) r (field ν P (box N)) := by
  induction t with
  | last K =>
    change Regular P K κ δ at hr
    rw [Route.length,Nat.cast_one,one_mul]
    have he : InteriorCost (regularWord ν P) K d D := Stable.interior (hc hr)
    exact ⟨he.entries hp hd hD N,fun μ => he.stage hp hd hD μ N⟩
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G _ ih =>
    change Regular P J κ δ ∧ Suitable r (coarse P J) κ δ at hr
    have he : InteriorCost (regularWord ν P) J d D := Stable.interior (hc hr.1)
    obtain ⟨hy,hg⟩ := ih (hp.next J) hr.2
    rw [field_coarse] at hy hg
    rw [Route.length,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact ⟨LocalEntries.prepend (he.entries hp hd hD N) hy,fun μ => ⟨he.stage hp hd hD μ N,hg μ⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
