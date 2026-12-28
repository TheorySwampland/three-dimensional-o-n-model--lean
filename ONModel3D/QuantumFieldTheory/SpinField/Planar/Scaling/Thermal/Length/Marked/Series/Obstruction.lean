module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit

/-! Strict negativity is required only along the selected roots.
A lower axial reading at the field radius suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Critical Filter NonGaussian
open Return (Schedule Family middle)
open FirstZero.Return (Tail)

variable {D α B ρ C : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2}

theorem negative_at (ht : Current.BoundedTwist) (hF : Family s F)
    (hα : 0 < α) (hB : 0 < B) (hh : History s E α B) :
    ∀ U : Tail, E ∈ U.val → fourthCumulant (F U) first (fun _ => plateau) < 0 := by
  obtain ⟨c,hc,hd⟩ := hh.axis hα hB
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hc
  refine Marked.negative hF (show (0:ℝ) < 3*ε/4 by positivity) ?_
  have hR := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp s.grows
  filter_upwards [hd,hR.eventually_ge_atTop 64] with k hk hu he
  have h := hg (s.b k) (2^(s.u k)) hu (hk he)
  unfold Return.Schedule.field
  linarith only [h,gap_le (s.b k) (s.u k)]

theorem obstruct (ht : Current.BoundedTwist) (hE : E ⊆ middle)
    (hden : IntegerCharge.Growth.Return.Dense E) (hα : 0 < α) (hB : 0 < B)
    (hh : History s E α B) (hp : WidePairs s E α ρ C) (hr : Reflected α ρ C) : False := by
  obtain ⟨F,hF⟩ := Return.family s
  obtain ⟨c,hc,hd⟩ := hh.axis hα hB
  obtain ⟨ε,hε,hs⟩ := hp.to_square hc hd hr
  exact impossible_of_square hF hE hden hα hB hh hε hs (negative_at ht hF hα hB hh)


open NonGaussian.Budget

/-- The width of the final interval is chosen only after all the
distance-dependent label costs have been fixed. -/
theorem find_of_reflected {δ A : ℝ} (ht : Current.BoundedTwist) (hα : 0 < α)
    (hδ : α < δ) (hA : 0 < A) (hr : Reflected α ρ C)
    (D : ℝ) (L : ℕ → ℕ) :
    ∃ N : ℕ, ∀ (β : Band) (n : ℕ), N ≤ n → (2:ℝ)^n * m β ≤ D →
      Charge.Regular (X β) (1+δ) A (2^n) →
      ∃ i j, margin L N n i j ∧ IsRecord (dyadicLog (X β)) (1+α) i ∧
        IsRecord (dyadicLog (X β)) (1+α) j ∧ ¬ Wide α ρ C β i j := by
  by_contra! h
  choose b n hn hm hg hw using fun s => h (budget s)
  have hd := root_density hα hδ hA hn hg
  have hh := root_history hα hn hm
  refine obstruct ht ?_ hd hα (by positivity) hh (pairs hn hm hw) hr
  exact fun _ he => he.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
