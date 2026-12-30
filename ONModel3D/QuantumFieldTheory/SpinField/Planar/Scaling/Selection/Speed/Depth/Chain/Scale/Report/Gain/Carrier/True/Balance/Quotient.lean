module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite exchange is a logarithm of the posterior mean of the same
central quotient used for the exchange with fixed exterior spins. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (Masks Stair earlier)
open Recovery.Letter.Restart (Repeated)
variable {κ δ : ℝ} {n k : ℕ}

open Tier (mix mix_in mix_out quot swapAt)
open Real (log exp)
open Recovery.Layer.Band (domain)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open scoped ProbabilityTheory

variable [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C] {R : Sensor C 0 L}

omit [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem swap_weight (P : Sensor F 0 L) (R : Sensor C 0 L)
    (x : Word (F × C) n) (κ : ℝ) (τ : Ω) :
    (mix P R (earlier 0)).weight x τ * quot P R κ (extend x 0) τ =
      κ*(Fintype.card C:ℝ)/Fintype.card F * (mix P R (insert 0 (earlier 0))).weight x τ := by
  have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hf : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hz : (0:Site) ∉ earlier 0 := fun h => lt_irrefl (toLex (0:Site)) h
  let j : ↥(box n) := ⟨0,by simp [box,Fintype.mem_piFinset]⟩
  have he : extend x 0 = x j := congrFun (restrict_extend x) j
  let M := mix P R (earlier 0)
  let M' := mix P R (insert 0 (earlier 0))
  have hrest : ∏ i ∈ univ.erase j, (M.read τ i.val).mass (x i) =
      ∏ i ∈ univ.erase j, (M'.read τ i.val).mass (x i) := by
    refine prod_congr rfl fun i hi => ?_
    have hne : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Subtype.ext h)
    unfold M M'
    by_cases hs : i.val ∈ earlier 0
    · rw [mix_in hs,mix_in (Set.mem_insert_of_mem _ hs)]
    · rw [mix_out hs,mix_out (by simp [hs,hne])]
  change (∏ i, (M.read τ i.val).mass (x i)) * _ =
    _ * ∏ i, (M'.read τ i.val).mass (x i)
  rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ
    (fun i => (M'.read τ i.val).mass (x i)) (mem_univ j),hrest,
    show (M.read τ j.val).mass (x j) = _ from mix_out (P := P) (Q := R) hz τ (x j),
    show (M'.read τ j.val).mass (x j) = _ from
      mix_in (P := P) (Q := R) (Set.mem_insert (0:Site) (earlier 0)) τ (x j),he,quot]
  have hq := (R.read τ 0).positive (x j).2
  field_simp

theorem bill_mean (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (R : Sensor C 0 L)
    (hκ : 0 < κ) (x : Word (F × C) n) :
    bill ν P R (box n) 0 x = log (κ*(Fintype.card C:ℝ)/Fintype.card F) -
      log (∫ τ, quot P R κ (extend x 0) τ ∂(mix P R (earlier 0)).posterior ν n x) := by
  have hc : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hf : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  let M := mix P R (earlier 0)
  let M' := mix P R (insert 0 (earlier 0))
  let r := κ*(Fintype.card C:ℝ)/Fintype.card F
  have hr : 0 < r := by positivity
  have hi : (∫ τ, quot P R κ (extend x 0) τ ∂M.posterior ν n x) =
      r*M'.mass ν x / M.mass ν x := by
    rw [eq_div_iff (M.mass_pos ν x).ne',mul_comm,M.posterior_mean]
    simp only [M,swap_weight,integral_const_mul]
    rfl
  rw [bill,field_box,field_box,hi,Real.log_div (mul_pos hr (M'.mass_pos ν x)).ne'
    (M.mass_pos ν x).ne',Real.log_mul hr.ne' (M'.mass_pos ν x).ne']
  dsimp only [M,M',r]
  ring

theorem posterior_used {S : Set Site} {x y : Word (F × C) n}
    (h : ∀ i, (i.val ∈ S → (x i).1 = (y i).1) ∧ (i.val ∉ S → (x i).2 = (y i).2))
    (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (R : Sensor C 0 L) (f : Ω → ℝ) :
    (∫ τ, f τ ∂(mix P R S).posterior ν n x) = ∫ τ, f τ ∂(mix P R S).posterior ν n y := by
  have he : (mix P R S).weight x = (mix P R S).weight y := funext fun τ => by
    change ∏ i, ((mix P R S).read τ i.val).mass (x i) = ∏ i, ((mix P R S).read τ i.val).mass (y i)
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ S
    · rw [mix_in hi,mix_in hi,(h i).1 hi]
    · rw [mix_out hi,mix_out hi,(h i).2 hi]
  have ht : (mix P R S).mass ν x = (mix P R S).mass ν y := by
    simp only [Recovery.Letter.Sensor.mass,he]
  apply mul_left_cancel₀ ((mix P R S).mass_pos ν x).ne'
  rw [Recovery.Letter.Sensor.posterior_mean,ht,Recovery.Letter.Sensor.posterior_mean,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
