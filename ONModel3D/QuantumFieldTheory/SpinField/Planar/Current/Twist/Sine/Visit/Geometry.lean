module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Single

/-! Averaging over the inner ball around one witness of each hit
bounds the number of enlarged balls met by any prescribed finite
set of sites. This also holds for sets already visited by the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)


open PhaseDiagram.Threshold (Side Cube project)
open Row (ball radius)

variable {P : Side} {t L : ℕ}

theorem single_count (ht : 1 ≤ t) (x : Cube P) :
    number (ball ((L+1)*t)) {x} ≤ Row.volume L * (t:ℝ)^3 := by
  have he : reached (ball ((L+1)*t)) {x} = ball ((L+1)*t) x := by
    simp only [reached,Finset.mem_singleton,exists_eq_left,Row.ball_centers]
  rw [number,he]
  exact Row.ball_size ht _

theorem count (ht : 1 ≤ t) (hp : 2*t < P.val) (T : Finset (Cube P)) :
    number (ball ((L+1)*t)) T ≤ Row.volume (L+1) * number (ball t) T := by
  let A := reached (ball ((L+1)*t)) T
  let D := reached (ball t) T
  let F := fun z w : Cube P => if z ∈ ball ((L+2)*t) w then (1:ℝ) else 0
  have hn (z w : Cube P) : 0 ≤ F z w := ite_nonneg zero_le_one le_rfl
  have h₁ (z : Cube P) (hz : z ∈ A) : (t:ℝ)^3 ≤ ∑ w ∈ D, F z w := by
    obtain ⟨x,hx,hz'⟩ := mem_reached.mp hz
    have he (w) (hw : w ∈ ball t x) : F z w = 1 := by
      refine ite_eq_left (Row.mem_ball.mpr ?_)
      refine (Row.radius_tri _ x _).trans ?_
      rw [Row.radius_swap z x,Row.radius_swap x w]
      exact (Nat.add_le_add (Row.mem_ball.mp hz') (Row.mem_ball.mp hw)).trans_eq (by ring)
    have hd : ball t x ⊆ D := by
      intro w hw
      refine mem_reached.mpr ⟨x,hx,Row.mem_ball.mpr ?_⟩
      rw [Row.radius_swap]
      exact Row.mem_ball.mp hw
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hd (fun w _ _ => hn z w))
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Row.ball_lower hp _
  have h₂ (w : Cube P) : (∑ z ∈ A, F z w) ≤ Row.volume (L+1) * (t:ℝ)^3 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hn z w)).trans ?_
    have he : (∑ z, F z w) = ((ball ((L+2)*t) w).card : ℝ) := by simp [F]; rfl
    exact he.trans_le (Row.ball_size ht _)
  have hu := Finset.sum_le_sum (s := A) h₁
  rw [Finset.sum_comm (s := A),Finset.sum_const,nsmul_eq_mul] at hu
  have hv := hu.trans (Finset.sum_le_sum fun w _ => h₂ w)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (D.card:ℝ)] at hv
  exact le_of_mul_le_mul_right hv (pow_pos (Nat.cast_pos.mpr ht) 3)

theorem cube_cover (ht : 1 ≤ t) (hp : 2*t < P.val) (L : ℕ) :
    Cover (ball (P := P) t) (ball ((L+1)*t)) (Row.volume (L+1)) (Row.volume L * (t:ℝ)^3) :=
  ⟨fun z => Row.ball_mono z (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)),
    single_count ht,count ht hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
