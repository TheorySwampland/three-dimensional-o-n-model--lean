module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Motion to a point witnessing half of the supremum in the speed
envelope. Its time offset may diverge. Integrating the exponential
majorant leaves a bound in terms of the signal at the witness alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Filter Real Set
open scoped Topology

variable {b H G : ℝ → ℝ} {ℓ t₀ B β η C t s L : ℝ}

theorem vanishing (hH : Envelope H ℓ) (hℓ : 0 < ℓ) : Tendsto H atTop (𝓝 0) := by
  obtain ⟨D,hD,hc⟩ := hH.compare
  apply tendsto_of_seq_tendsto
  intro u hu
  obtain ⟨n,hn,hgap⟩ := exists_preceding 0 hℓ hu
  have ht := ((hH.tendsto_cost 0 hℓ one_pos).comp hn).const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => hH.nonneg _) ?_ ht
  filter_upwards [hgap,((tendsto_time 0 hℓ).comp hn).eventually hc] with i h h'
  exact (h' _ h).2.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (error_pos _ _).le) (zero_le_one.trans hD))

private theorem primitive {F D : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (D x) x) (hs : L ≤ s) (ht : L ≤ t)
    (h : ∀ x ≥ L, DifferentiableAt ℝ G x ∧ |deriv G x| ≤ D x) :
    |G s - G t| ≤ |F s - F t| := by
  have hu : MonotoneOn (fun x => F x + G x) (Ici L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => ((hF x).add (h x hx).1.hasDerivAt).continuousAt.continuousWithinAt)
      (f' := fun x => D x + deriv G x)
      (fun x hx => ((hF x).add (h x (interior_subset hx)).1.hasDerivAt).hasDerivWithinAt) ?_
    intro x hx
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (h x (interior_subset hx)).2).1
  have hd : MonotoneOn (fun x => F x - G x) (Ici L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => ((hF x).sub (h x hx).1.hasDerivAt).continuousAt.continuousWithinAt)
      (f' := fun x => D x - deriv G x)
      (fun x hx => ((hF x).sub (h x (interior_subset hx)).1.hasDerivAt).hasDerivWithinAt) ?_
    exact fun x hx => sub_nonneg.mpr (abs_le.mp (h x (interior_subset hx)).2).2
  rcases le_total t s with hts | hst
  · exact (abs_le.mpr (by constructor <;> linarith only [hu ht hs hts,hd ht hs hts]) :
      |G s - G t| ≤ F s - F t).trans (le_abs_self _)
  rw [abs_sub_comm (F s)]
  exact (abs_le.mpr (by constructor <;> linarith only [hu hs ht hst,hd hs ht hst]) :
    |G s - G t| ≤ F t - F s).trans (le_abs_self _)

private theorem segment (hη : 0 < η) (hC : 0 ≤ C) (hs : L ≤ s) (ht : L ≤ t)
    (h : ∀ x ≥ L, DifferentiableAt ℝ G x ∧ |deriv G x| ≤ C * exp (η * |x-t|)) :
    |G s - G t| ≤ C / η * exp (η * |s-t|) := by
  let F (x : ℝ) := C / η * (exp (η * (x-t)) - exp (-(η * (x-t))))
  let D (x : ℝ) := C * (exp (η * (x-t)) + exp (-(η * (x-t))))
  have hF (x : ℝ) : HasDerivAt F (D x) x := by
    have hu := ((hasDerivAt_id' x).sub_const t).const_mul η
    unfold F D
    convert (hu.exp.sub hu.neg.exp).const_mul (C / η) using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hD (x : ℝ) : C * exp (η * |x-t|) ≤ D x := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rcases le_total t x with hx | hx
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos (sub_nonpos.mpr hx),mul_neg]
    exact le_add_of_nonneg_left (exp_pos _).le
  refine (primitive hF hs ht fun x hx => ⟨(h x hx).1, (h x hx).2.trans (hD x)⟩).trans ?_
  rw [show F t = 0 by simp [F],sub_zero]
  unfold F
  rw [abs_mul,abs_of_nonneg (div_nonneg hC hη.le)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hη.le)
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self (s-t)) hη.le)
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs (s-t)) hη.le)
  rw [mul_neg] at h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,exp_pos (η * (s-t)),exp_pos (-(η * (s-t)))]

theorem variation (hη : 0 < η) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (hβ : 0 < β) (hβ' : β < 1)
    (h : Bound (exponential b t₀ η) β G) :
    ∃ A > (0:ℝ), ∃ L : ℝ, ∀ t ≥ L, ∀ s ≥ L,
      error β t ≤ exponential b t₀ η t →
      exponential b t₀ η t ≤ 2 * exp (-η * |s-t|) * b s →
      |G s - G t| ≤ A * b s := by
  obtain ⟨C,hC,hg⟩ := h
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((Equator.Peak.eventually_slow hβ hβ' hη).and
    (hg.and (eventually_ge_atTop t₀)))
  have hs := (hL L le_rfl).1
  refine ⟨4*C/η+1,by positivity,L,?_⟩
  intro t ht s hu he hp
  have ha := exponential_nonneg hη.le hb hB t
  have hsgn := hb s (hL s hu).2.2
  have hstep (x : ℝ) (hx : L ≤ x) :
      DifferentiableAt ℝ G x ∧ |deriv G x| ≤ 2*C*exponential b t₀ η t * exp (η*|x-t|) := by
    have hd := (hL x hx).2.1
    have herr := (hs x hx t ht).trans he
    rw [Equator.Peak.weight,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at herr
    have hsum := add_le_add (exponential_le_mul hη.le hb hB x t) herr
    refine ⟨hd.1,hd.2.trans ((mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring))⟩
  refine (segment hη (by positivity) hu ht hstep).trans ?_
  calc
    _ ≤ 2*C*(2 * exp (-η * |s-t|) * b s) / η * exp (η * |s-t|) := by
      gcongr
    _ = 4*C/η * b s := by
      rw [neg_mul,exp_neg]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hsgn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
