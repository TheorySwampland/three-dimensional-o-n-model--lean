module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Outside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the log exchange in the finite word with the exchange given
the exterior spins. Unused letters are averaged with private coins. -/

@[expose] public section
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

open Tier (refill quot_test quot_depends quot_bounds)
open Block (region)

private theorem log_diff {a b x : ℝ} (hκ : 0 < κ) (ha : κ ≤ a) (hb : κ ≤ b)
    (h : |a-b| ≤ x) : |log a - log b| ≤ κ⁻¹*x := by
  have hx : 0 ≤ x := (abs_nonneg _).trans h
  have hbnd {a b : ℝ} (ha : κ ≤ a) (hb : κ ≤ b) (h : |a-b| ≤ x) : log a - log b ≤ κ⁻¹*x := by
    have ha' := hκ.trans_le ha
    have hb' := hκ.trans_le hb
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne',div_le_iff₀ hb']
    calc
      _ ≤ x := (le_abs_self _).trans h
      _ = κ⁻¹*x*κ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  exact abs_le.mpr ⟨by linarith only [hbnd hb ha (by rwa [abs_sub_comm])],hbnd ha hb h⟩

def difference (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (R : Sensor C 0 L)
    (x : Word (F × C) n) (σ : Ω) :=
  swapAt P R (domain n) 0 (extend x) σ - bill ν P R (box n) 0 x

omit [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem difference_bound (hκ : 0 < κ) (hκ' : κ ≤ 1) (hP : Floor P κ) (hR : Floor R κ)
    (ν : ProbabilityMeasure Ω) (x : Word (F × C) n) (σ : Ω) :
    |difference ν P R x σ| ≤ 4 * |log κ| := by
  have ht : domain n ⊆ box n := Critical.Cut.box_subset (Nat.sub_le n 4)
  have hz : (0:Site) ∈ domain n := by simp [domain,box,Fintype.mem_piFinset]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (Tier.swap_bound hκ hκ' hP hR ht hz (extend x) σ)
    (bill_bound hκ hκ' hP hR ν 0 x)).trans ?_
  linarith only [abs_nonneg (log κ)]

theorem difference_le (hκ : 0 < κ) (hP : Floor P κ) (hR : Floor R κ)
    {Z : Word (F × C) n × Ω → ℝ}
    (hZ : ∀ (y : Word (F × C) n) (σ : Ω) (f : Ω → ℝ), Test f 1 →
      DependsOn f (region 0 L (box 0) : Set Site) →
      |(∫ ξ, f ξ ∂(resample (mix P R (earlier 0)) y (domain n) σ).toMeasure) -
        ∫ ξ, f ξ ∂(mix P R (earlier 0)).posterior ν n y| ≤ Z (y,σ))
    (x : Word (F × C) n) (σ : Ω) :
    |difference ν P R x σ| ≤ (κ^2)⁻¹ * refill (earlier 0) (fun y => Z (y,σ)) x := by
  have ht : domain n ⊆ box n := Critical.Cut.box_subset (Nat.sub_le n 4)
  have hz : (0:Site) ∈ domain n := by simp [domain,box,Fintype.mem_piFinset]
  let f := quot P R κ (extend x 0)
  have hf : Test f 1 := quot_test hκ hP hR _
  have hd : DependsOn f (region 0 L (box 0) : Set Site) := by
    intro τ ξ h
    refine quot_depends (P := P) (κ := κ) R (extend x 0) fun z h' => h z ?_
    refine Block.mem_region.mpr ?_
    rw [Block.mem_tile.mp h']
    simp [Critical.mem_box_norm]
  have hi (μ : Measure Ω) [IsProbabilityMeasure μ] : κ^2 ≤ ∫ τ, f τ ∂μ := by
    simpa using integral_mono (integrable_const (κ^2)) (hf.integrable μ)
      fun τ => (quot_bounds hκ hP hR (extend x 0) τ).1
  rw [difference,Tier.swap_mean hκ ht hz,restrict_extend,bill_mean ν P R hκ,
    sub_sub_sub_cancel_left,abs_sub_comm]
  refine log_diff (pow_pos hκ 2) (hi _) (hi _) ?_
  refine Tier.refill_bound (S := earlier 0) fun y hy => ?_
  rw [Tier.resample_used hy (domain n) σ hf.1,posterior_used hy ν P R]
  exact hZ y σ _ hf hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
