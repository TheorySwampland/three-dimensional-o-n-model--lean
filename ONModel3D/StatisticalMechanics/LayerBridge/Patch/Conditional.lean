module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Local

/-! Conditional sign averages on a smaller block, os/vector/patch.md,
lines 41–49. Freeze the exterior signs, then exchange the two inner
assignments as in Critical.Replacement.Consistency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Amplitude (prob sum_prob read put read_put put_read w value profile outside)
open Replacement (exchange exchange_involutive signAt)
open scoped unitInterval

variable {D Λ : Finset Site}

def freeze (D : Finset Site) (z : Site → ℝ) (b : Assignment Λ) : Site → ℝ :=
  fun x => if x ∈ D then z x else value z b x

theorem freeze_put (h : D ⊆ Λ) (z : Site → ℝ) (b : Assignment Λ) (a : Assignment D) :
    freeze D z (put h b a) = freeze D z b := by
  funext x
  by_cases hx : x ∈ D
  · simp [freeze,hx]
  · by_cases hy : x ∈ Λ <;> simp [freeze,hx,value,signAt,hy,put]

theorem w_put (h : D ⊆ Λ) (β : ℝ) (z : Site → ℝ) (b : Assignment Λ) (a : Assignment D) :
    w β z (put h b a) = outside β D z b * w β (freeze D z b) a := by
  let u : ↥D → I := fun _ => 1
  have hz : profile z z u = z := by
    funext x
    by_cases hx : x ∈ D <;> simp [profile,hx,AxialComparison.radius,u]
  have hb : profile z (value z b) u = freeze D z b := by
    funext x
    by_cases hx : x ∈ D <;> simp [profile,hx,AxialComparison.radius,u,freeze]
  have he := Amplitude.w_exchange h β z z u b a
  rw [hz,hb] at he
  exact he

private theorem prob_exchange (h : D ⊆ Λ) (β : ℝ) (z : Site → ℝ)
    (p : Assignment Λ × Assignment D) :
    prob β (freeze D z (exchange h p).1) (exchange h p).2 * prob β z (exchange h p).1 =
      prob β (freeze D z p.1) p.2 * prob β z p.1 := by
  rcases p with ⟨b,a⟩
  change prob β (freeze D z (put h b a)) (read h b) * prob β z (put h b a) =
    prob β (freeze D z b) a * prob β z b
  have hb := w_put h β z b (read h b)
  rw [put_read] at hb
  rw [freeze_put]
  simp only [prob,div_mul_div_comm]
  rw [w_put,hb]
  ring

theorem mean_update (h : D ⊆ Λ) (β : ℝ) (z : Site → ℝ) (F : Assignment Λ → ℝ) :
    mean β Λ z F = mean β Λ z (fun b =>
      mean β D (freeze D z b) (fun a => F (put h b a))) := by
  let G (p : Assignment Λ × Assignment D) :=
    F p.1 * (prob β (freeze D z p.1) p.2 * prob β z p.1)
  calc
    _ = ∑ p, G p := by
      simp only [G,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,
        sum_prob,one_mul,mean]
    _ = ∑ p, G (exchange h p) := (Equiv.sum_comp (exchange_involutive h).toPerm G).symm
    _ = _ := by
      simp only [G,prob_exchange,Fintype.sum_prod_type,mean,Finset.sum_mul,mul_assoc]
      rfl

theorem mean_restrict (h : D ⊆ Λ) (β : ℝ) (z : Site → ℝ) (F : Assignment D → ℝ) :
    mean β Λ z (fun b => F (read h b)) =
      mean β Λ z (fun b => mean β D (freeze D z b) F) := by
  simpa only [read_put] using mean_update h β z (fun b => F (read h b))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
