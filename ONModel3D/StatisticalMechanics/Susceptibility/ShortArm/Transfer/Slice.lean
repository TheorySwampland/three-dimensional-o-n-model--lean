module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice.Result
import Mathlib.Tactic

/-! The comparison gives a common lower bound on every exterior slice
of the reference graph. Average this bound with the correct conditional
normalization and then insert the periodic estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open ExternalField (Profile axial)
open FixedCenter.Large.Response (tilt)
open LeeYang (mean)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {a j : Fin N} {β h Z : ℝ} {n r P : ℕ}

theorem empty_data (hβ : 0 ≤ β) {w : Profile N}
    (hw : ∀ x ∈ box r, ∀ i, |w x i - axial j h x i| ≤ 6*β)
    (hi : ∀ x ∈ box r, rad x < r → w x = axial j h x) :
    Clamp.Data β j h r w (0 : Empty → ↥(box r) → ℝ) := by
  refine ⟨hw,hi,fun _ _ => le_rfl,fun _ => ?_,fun _ _ _ => rfl⟩
  simp only [Fintype.sum_empty]
  positivity

theorem empty_action (β : ℝ) (a j : Fin N) (n r : ℕ) (w : Profile N) :
    Clamp.action β a j n r w (0 : Empty → ↥(box r) → ℝ) =
      Wall.add (ExternalField.action β (box r) w 0) j (Wire.face r) ((n:ℝ)^200) := by
  funext σ
  simp [Clamp.action,Wire.action,Wire.extra,Wall.add]

private theorem absorb (hn : 3 ≤ n) (P : ℕ) :
    (1+1/(n:ℝ))*(1/(n:ℝ)^(P+1)) + 1/(n:ℝ)^(P+1) ≤ 1/(n:ℝ)^P := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ (n:ℝ) := by linarith only [hn']
  have h₂ : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le one_pos h₁ |>.trans_eq one_div_one
  have hp := zero_lt_one.trans_le h₁
  rw [← add_one_mul, pow_succ]
  refine (mul_le_mul_of_nonneg_right (show 1+1/(n:ℝ)+1 ≤ n by linarith only [h₂,hn'])
    (by positivity)).trans_eq ?_
  field_simp

theorem slice {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (hβ : 0 ≤ β) (hn : 3 ≤ n) (a j : Fin N) (h : ℝ) {p : Site →+ T}
    (hi : Set.InjOn p (box (r+2) : Set Site))
    {F : Pattern N (box r) → ℝ} (hF : Continuous F)
    (hs : mean (Wall.add (tilt β p j h) j ((Wire.wall r).image p) ((n:ℝ)^200))
      (fun σ => F (fun x => σ (p x.val))) ≤ 1/(n:ℝ)^(P+1))
    (hc : ∀ w : Profile N, Clamp.Data β j h r w (0 : Empty → ↥(box r) → ℝ) →
      Z ≤ (1+1/(n:ℝ)) * mean (Clamp.action β a j n r w (0 : Empty → ↥(box r) → ℝ)) F +
        1/(n:ℝ)^(P+1)) : Z ≤ 1/(n:ℝ)^P := by
  have hpos : 0 < 1+1/(n:ℝ) := by positivity
  have hl : (Z - 1/(n:ℝ)^(P+1))/(1+1/(n:ℝ)) ≤ 1/(n:ℝ)^(P+1) := by
    refine le_trans (Reference.Slice.lower hβ j h _ hi hF ?_) hs
    intro w hw hu
    have hb := hc w (empty_data hβ hw hu)
    rw [empty_action] at hb
    rw [div_le_iff₀ hpos,mul_comm,sub_le_iff_le_add]
    exact hb
  rw [div_le_iff₀ hpos,mul_comm,sub_le_iff_le_add] at hl
  exact hl.trans (absorb hn P)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
