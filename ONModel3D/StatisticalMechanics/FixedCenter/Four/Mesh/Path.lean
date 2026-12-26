module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Step
import Mathlib.Tactic

/-! Clipping paths to the observed times. In the forward direction one retains
the past through the left endpoint, in reverse the future from the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

abbrev Path (m : ℕ) (ι : Type) := Fin (m+1) × ι → ℝ

def clock (rev : Bool) (j : Fin m) (k : Fin (m+1)) :=
  if rev then max k j.succ else min k j.castSucc

def restrict (rev : Bool) (j : Fin m) (y : Path m ι) : Path m ι :=
  fun e => y (clock rev j e.1,e.2)

def watch (rev : Bool) (j : Fin m) (W : Sample m ι) : Path m ι :=
  fun e => X W (clock rev j e.1).val e.2

def diff (rev : Bool) (j : Fin m) (y : Path m ι) (i : ι) :=
  if rev then y (j.castSucc,i) - (j.val:ℝ)/(j.val+1:ℝ) * y (j.succ,i)
  else y (j.succ,i) - y (j.castSucc,i)

def innovation (rev : Bool) (j : Fin m) (W : Sample m ι) :=
  if rev then residual W j else W j

def scale (rev : Bool) (j : Fin m) (Δ : ℝ) :=
  if rev then (j.val:ℝ)/(j.val+1:ℝ)*Δ else Δ

def earlier (rev : Bool) (k j : Fin m) : Prop := if rev then j < k else k < j

theorem earlier_ne {rev : Bool} {j k : Fin m} (h : earlier rev k j) : k ≠ j := by
  unfold earlier at h
  split at h <;> omega

theorem continuous_watch (rev : Bool) (j : Fin m) :
    Continuous (watch (ι := ι) rev j) :=
  continuous_pi fun e => (continuous_apply e.2).comp (continuous_X _)

theorem continuous_restrict (rev : Bool) (j : Fin m) :
    Continuous (restrict (ι := ι) rev j) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_diff (rev : Bool) (j : Fin m) : Continuous (diff (ι := ι) rev j) := by
  cases rev <;> unfold diff <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem restrict_watch {rev : Bool} {j k : Fin m} (h : earlier rev k j) (W : Sample m ι) :
    restrict rev k (watch rev j W) = watch rev k W := by
  funext e
  have he : clock rev j (clock rev k e.1) = clock rev k e.1 := by
    cases rev <;> simp [earlier,clock] at h ⊢ <;> omega
  simp only [restrict,watch,he]

theorem diff_watch {rev : Bool} {j k : Fin m} (h : earlier rev k j) (W : Sample m ι) :
    diff rev k (watch rev j W) = innovation rev k W := by
  have h₀ : clock rev j k.castSucc = k.castSucc := by
    cases rev <;> simp [earlier,clock] at h ⊢ <;> omega
  have h₁ : clock rev j k.succ = k.succ := by
    cases rev <;> simp [earlier,clock] at h ⊢ <;> omega
  funext i
  cases rev
  · simp only [diff,watch,innovation,Bool.false_eq_true,↓reduceIte,h₁,h₀,Fin.val_succ,
      Fin.val_castSucc, X_succ, Pi.add_apply]
    ring
  simp only [diff,watch,innovation,residual,↓reduceIte,h₁,h₀,Fin.val_succ,Fin.val_castSucc]

theorem scale_bounds (rev : Bool) (j : Fin m) (hΔ : 0 < Δ) :
    0 ≤ scale rev j Δ ∧ scale rev j Δ ≤ Δ := by
  unfold scale
  split
  · exact ⟨by positivity,mul_le_of_le_one_left hΔ.le ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_right one_pos.le))⟩
  exact ⟨hΔ.le,le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
