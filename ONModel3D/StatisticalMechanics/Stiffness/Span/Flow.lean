module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Score
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quadrant derivatives of combinations of heights by conductances, sums and
inverses. A common bound for the logarithmic derivatives of the heights gives
twice this bound for every combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Color (swirlAt)
open Mark (Axes)

variable {N : ℕ+} {E : Axes N} {k : Site} {U V : Set (SpinConfiguration N)}
  {w B B' G G' D D' : SpinConfiguration N → ℝ}

/-- A positive function G with the continuous quadrant derivative D at the site k
on the set U. On V the logarithmic derivative with the weight w is at most B. -/
structure Flows (E : Axes N) (k : Site) (U V : Set (SpinConfiguration N))
    (w B G D : SpinConfiguration N → ℝ) : Prop where
  positive : ∀ η ∈ U, 0 < G η
  continuous : ContinuousOn G U
  continuous_deriv : ContinuousOn D U
  deriv : ∀ η ∈ U, HasDerivAt (fun θ => G (swirlAt E k θ η)) (D η) 0
  bound : ∀ η ∈ U, η ∈ V → |w η * D η| ≤ B η * G η

namespace Flows

theorem mono (h : Flows E k U V w B G D) (hB : ∀ η ∈ U, η ∈ V → B η ≤ B' η) :
    Flows E k U V w B' G D :=
  ⟨h.positive, h.continuous, h.continuous_deriv, h.deriv, fun η hU hV => (h.bound η hU hV).trans
    (mul_le_mul_of_nonneg_right (hB η hU hV) (h.positive η hU).le)⟩

theorem mul (h : Flows E k U V w B G D) (h' : Flows E k U V w B' G' D') :
    Flows E k U V w (fun η => B η + B' η) (fun η => G η * G' η)
      fun η => D η * G' η + G η * D' η where
  positive η hη := mul_pos (h.positive η hη) (h'.positive η hη)
  continuous := h.continuous.mul h'.continuous
  continuous_deriv := (h.continuous_deriv.mul h'.continuous).add (h.continuous.mul h'.continuous_deriv)
  deriv η hη := by
    have h1 := (h.deriv η hη).fun_mul (h'.deriv η hη)
    simpa only [Local.swirlAt_zero] using h1
  bound η hU hV := by
    have p1 := h.positive η hU
    have p2 := h'.positive η hU
    have h1 := mul_le_mul_of_nonneg_right (h.bound η hU hV) p2.le
    have h2 := mul_le_mul_of_nonneg_left (h'.bound η hU hV) p1.le
    calc _ = |w η * D η * G' η + G η * (w η * D' η)| := by congr 1; ring
      _ ≤ |w η * D η| * G' η + G η * |w η * D' η| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul (w η * D η), abs_mul (G η), abs_of_pos p1, abs_of_pos p2]
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

theorem sum {ι : Type} {s : Finset ι} (hs : s.Nonempty) {G D : ι → SpinConfiguration N → ℝ}
    (h : ∀ i ∈ s, Flows E k U V w B (G i) (D i)) :
    Flows E k U V w B (fun η => ∑ i ∈ s, G i η) fun η => ∑ i ∈ s, D i η where
  positive η hη := Finset.sum_pos (fun i hi => (h i hi).positive η hη) hs
  continuous := continuousOn_finsetSum _ fun i hi => (h i hi).continuous
  continuous_deriv := continuousOn_finsetSum _ fun i hi => (h i hi).continuous_deriv
  deriv η hη := HasDerivAt.fun_sum fun i hi => (h i hi).deriv η hη
  bound η hU hV := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
      (h i hi).bound η hU hV)

theorem const_mul (h : Flows E k U V w B G D) {c : ℝ} (hc : 0 < c) :
    Flows E k U V w B (fun η => c * G η) fun η => c * D η where
  positive η hη := mul_pos hc (h.positive η hη)
  continuous := continuousOn_const.mul h.continuous
  continuous_deriv := continuousOn_const.mul h.continuous_deriv
  deriv η hη := (h.deriv η hη).const_mul c
  bound η hU hV := by
    rw [mul_left_comm, abs_mul, abs_of_pos hc, mul_left_comm (B η)]
    exact mul_le_mul_of_nonneg_left (h.bound η hU hV) hc.le

theorem inv (h : Flows E k U V w B G D) :
    Flows E k U V w B (fun η => (G η)⁻¹) fun η => -D η / G η ^ 2 where
  positive η hη := inv_pos.mpr (h.positive η hη)
  continuous := h.continuous.inv₀ fun η hη => (h.positive η hη).ne'
  continuous_deriv := h.continuous_deriv.neg.div (h.continuous.pow 2) fun η hη =>
    (pow_pos (h.positive η hη) 2).ne'
  deriv η hη := by
    have h1 := (h.deriv η hη).fun_inv (by
      rw [Local.swirlAt_zero]
      exact (h.positive η hη).ne')
    simpa only [Local.swirlAt_zero] using h1
  bound η hU hV := by
    have p := h.positive η hU
    have e : w η * (-D η / G η ^ 2) = -(w η * D η) / G η ^ 2 := by ring
    rw [e, abs_div, abs_neg, abs_of_pos (pow_pos p 2), div_le_iff₀ (pow_pos p 2)]
    refine (h.bound η hU hV).trans_eq ?_
    field_simp

end Flows

/-- Combinations of heights with a common bound of the logarithmic derivatives. -/
theorem Shape.flows {β : ℝ} {S : Set Site} {b : Bool} {f : (Site → ℝ) → (Site → ℝ) → ℝ}
    (h : Shape β S b f) (hβ : 0 < β) {X Y : SpinConfiguration N → Site → ℝ}
    {DX DY : Site → SpinConfiguration N → ℝ} (hB : ∀ η ∈ U, η ∈ V → 0 ≤ B η)
    (hX : ∀ z ∈ S, Flows E k U V w B (fun η => X η z) (DX z))
    (hY : ∀ z ∈ S, Flows E k U V w B (fun η => Y η z) (DY z)) :
    ∃ D, Flows E k U V w (fun η => 2 * B η) (fun η => f (X η) (Y η)) D := by
  have h2 : ∀ η ∈ U, η ∈ V → B η ≤ 2 * B η := fun η hU hV => by linarith only [hB η hU hV]
  have e : (fun η => B η + B η) = fun η => 2 * B η := funext fun η => (two_mul _).symm
  induction h with
  | first hz => exact ⟨_, (hX _ hz).mono h2⟩
  | second hz => exact ⟨_, (hY _ hz).mono h2⟩
  | @wire u v hu hv =>
    have h3 := (hY u hu).mul (hX v hv)
    have h4 := (hY v hv).mul (hX u hu)
    rw [e] at h3 h4
    have h5 := (Flows.sum (s := (Finset.univ : Finset Bool)) Finset.univ_nonempty
      (G := fun c η => if c then Y η u * X η v else Y η v * X η u)
      (D := fun c η => if c then DY u η * X η v + Y η u * DX v η else DY v η * X η u + Y η v * DX u η)
      fun c _ => by
        cases c
        · simpa using h4
        · simpa using h3).const_mul hβ
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h5
    exact ⟨_, h5⟩
  | @sum b ι s f hs _ ih =>
    have h3 (i : ι) : ∃ D, i ∈ s → Flows E k U V w (fun η => 2 * B η) (fun η => f i (X η) (Y η)) D := by
      by_cases hi : i ∈ s
      · obtain ⟨D, hD⟩ := ih i hi
        exact ⟨D, fun _ => hD⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose D hD using h3
    exact ⟨_, Flows.sum hs fun i hi => hD i hi⟩
  | inv _ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨_, hD.inv⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
