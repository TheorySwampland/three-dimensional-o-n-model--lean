module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the physical initial data and the polynomial estimates to a nearby probe, without requiring a second realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c A E ρ a B W : ℝ}
    {r : Realization b t} {f g h : Words t → Direction}

omit [Fintype κ] [DecidableEq κ] in
theorem dominate {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B)
    (h₀ : Controlled t ε j k h A E) (he : 0 ≤ E) :
    Controlled t ε j k h B E :=
  fun w hw => (h₀ w hw).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) he)

theorem perturb (hK : 1 ≤ K) (hA : 2*K ≤ A) (hM : 1 ≤ M)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (hδ : δ ≤ 1)
    (hi : Initial b t ε j r f K c) (hf : Controlled t ε j k f K M)
    (hfg : ∀ w, Ready ε t j w → testNorm k 1 (f w-g w) ≤ δ) :
    Initial b t ε j r f A (c+δ) ∧ Initial b t ε j r g A (c+δ) ∧
    Controlled t ε j k f A (2*M) ∧ Controlled t ε j k g A (2*M) ∧
    Controlled t ε j k (f-g) A δ := by
  have hk := zero_le_one.trans hK
  have hm := zero_le_one.trans hM
  have hka := (le_mul_of_one_le_left hk (by norm_num : (1:ℝ) ≤ 2)).trans hA
  have h₁ (w : Words t) : K^(w.card+1) ≤ A^(w.card+1) := pow_le_pow_left₀ hk hka _
  have h₂ (w : Words t) : 2*K^(w.card+1) ≤ A^(w.card+1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*K) hA _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
      (pow_nonneg hk _)
  have h₃ (w) (hw : Ready ε t j w) : |coeff 0 (f w)-coeff 0 (g w)| ≤ δ := by
    rw [← map_sub]
    refine le_trans ?_ (hfg w hw)
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 (Nat.zero_le k) (f w-g w)
  have ht (w) (hw : Ready ε t j w) := (hi.target w hw).trans (h₁ w)
  have hx (w) (hw : Ready ε t j w) := (hi.close w hw).trans (mul_le_mul_of_nonneg_left (h₁ w) hc)
  refine ⟨⟨fun w hw => (hi.source w hw).trans (h₁ w),ht,?_⟩,⟨?_,ht,?_⟩,?_,?_,?_⟩
  · intro w hw
    exact (hx w hw).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd)
      (pow_nonneg (hk.trans hka) _))
  · intro w hw
    have hstep := h₃ w hw
    rw [abs_sub_comm] at hstep
    have hp : 1 ≤ K^(w.card+1) := one_le_pow₀ hK
    linarith only [abs_sub_abs_le_abs_sub (coeff 0 (g w)) (coeff 0 (f w)),
      hstep,hδ,hi.source w hw,h₂ w,hp]
  · intro w hw
    have hu : δ ≤ δ * A^(w.card+1) :=
      le_mul_of_one_le_right hd (one_le_pow₀ (hK.trans hka))
    have hclose := hx w hw
    have hstep := h₃ w hw
    rw [add_mul]
    linarith only [hu,hclose,hstep,abs_sub_le (coeff 0 (g w)) (coeff 0 (f w)) (r.point w),
      abs_sub_comm (coeff 0 (g w)) (coeff 0 (f w))]
  · intro w hw
    exact (hf w hw).trans (mul_le_mul (le_mul_of_one_le_left hm (by norm_num)) (h₁ w)
      (pow_nonneg hk _) (by positivity))
  · intro w hw
    have ha := sub_add_bound (testNorm k 1) (g w) (f w)
    rw [← neg_sub (f w) (g w),map_neg_eq_map] at ha
    have hh := le_mul_of_one_le_left (pow_nonneg hk (w.card+1)) hM
    have hp : 1 ≤ K^(w.card+1) := one_le_pow₀ hK
    have hb := mul_le_mul_of_nonneg_left (h₁ w) hm
    linarith only [ha,hh,hp,hb,hδ,hf w hw,hfg w hw]
  intro w hw
  exact (hfg w hw).trans (le_mul_of_one_le_right hd (one_le_pow₀ (hK.trans hka)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
