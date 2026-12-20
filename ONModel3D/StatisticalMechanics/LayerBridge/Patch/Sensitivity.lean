module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Free

/-! For a change at one amplitude, only the cell containing the site
contributes a sign error, os/vector/patch.md, line 45. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}

open Amplitude (profile_in profile_out abs_profile_le)
variable {l h : ℕ}

theorem profile_agree (ρ c : Site → ℝ) {t v : ↥D → I} {i : ↥D}
    (e : ∀ j, j ≠ i → t j = v j) (x : Site) (hx : x ≠ i.val) :
    profile ρ c t x = profile ρ c v x := by
  by_cases hd : x ∈ D
  · rw [profile_in _ _ _ hd, profile_in _ _ _ hd, AxialComparison.radius, AxialComparison.radius,
      e ⟨x,hd⟩ (fun hy => hx (congrArg Subtype.val hy))]
  · rw [profile_out _ _ _ hd, profile_out _ _ _ hd]

def volume (l : ℕ) : ℝ := ((2*l+1)^3 : ℕ)

theorem volume_nonneg (l : ℕ) : 0 ≤ volume l := Nat.cast_nonneg _

theorem card_cell (l : ℕ) (x : Site) : ((cell l x).card : ℝ) = volume l := by
  simp only [cell,move,Finset.card_map,Pressure.box_card,volume]

def factor (β : ℝ) (l : ℕ) := 1 + 12 * |β| * (2 * volume l)

theorem factor_nonneg (β : ℝ) (l : ℕ) : 0 ≤ factor β l := by
  have := volume_nonneg l
  unfold factor
  positivity

theorem Cover.sensitivity (C : Cover l h B) (β : ℝ) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    {F : C(↥C.region → Circle,ℝ)} (hF : UnitTest C.K F) (i : ↥C.region)
    (t v : ↥C.region → I) (he : ∀ j, j ≠ i → t j = v j) :
    |angular β C.region ρ 0 0 t F - angular β C.region ρ 0 0 v F| ≤
      factor β l * |balance (t i) - balance (v i)| := by
  obtain ⟨u,hu,hi⟩ := C.exists_cell i.property
  let G := fun b c : Assignment C.region => F (direction v b c)
  let Z (a : ↥C.region → I) := profile ρ 0 a
  have hz (a : ↥C.region → I) : ∀ x, |Z a x| ≤ 1 := abs_profile_le hρ hb (fun _ => by simp) a
  have ho (b c b' c' : Assignment C.region)
      (e : ∀ j : ↥C.region, j.val ∉ cell l u → b j = b' j ∧ c j = c' j) :
      |G b c - G b' c'| ≤ 2 * volume l := by
    rw [← card_cell l u]
    exact hF.change _ _ _ fun j hj => direction_congr rfl (e j hj).1 (e j hj).2
  have hd (b c : Assignment C.region) :
      |F (direction t b c) - G b c| ≤ |balance (t i) - balance (v i)| := by
    refine (hF i _ _ fun j hj => direction_congr (he j hj) rfl rfl).trans ?_
    split
    · exact dist_direction _ _ _ _ _
    · exact abs_nonneg _
  have hq (j : ↥C.region) (hj : j ≠ i) : otherBlock t j = otherBlock v j :=
    congrArg unitInterval.symm (he j hj)
  rw [factor,add_mul,one_mul]
  refine (abs_sub_le _ (pairMean β C.region (Z t) (Z (otherBlock t)) G) _).trans
    (add_le_add (abs_pair_diff hd) ?_)
  refine (pair_oscillation (C.cell_subset hu) (C.isolated hu) β (hz t) (hz v)
    (hz (otherBlock t)) (hz (otherBlock v)) hi (profile_agree ρ 0 he)
    (profile_agree ρ 0 hq) G (mul_nonneg (by norm_num) (volume_nonneg _)) ho).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_profile_sub hρ hb 0 0 t v i)
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (volume_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
