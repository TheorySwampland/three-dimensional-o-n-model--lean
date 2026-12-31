module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The far cutoffs leave the common local Hölder and length
bounds untouched. This comparison only uses the field in the
unit neighborhood of the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Critical Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Equator.Quiet.Profile.Primitive (Control)
open Optics (Whole window)
open scoped Topology

variable {G : Frame} {B M p R : ℝ} {g : Control} {S : Frame.Shell G.ν B g}
    {f ω : Point 2 → ℝ}

theorem pair_source (hf : Whole f) (hB : ∀ y, f y ∈ Icc (0:ℝ) B)
    (hp : 0 < p) (hr : 1 ≤ R) (hm : log R ≤ p*M)
    (hh : ∀ x, ‖x‖ ≤ 1 → ∀ y, dist y x ≤ 34*S.μ → |f y - f x| ≤ R * dist y x ^ S.σ)
    (hw : ∀ x, ‖x‖ ≤ 1 → exp (2*p*|ω x|) ≤ R)
    {i : ℕ} (hi : 34*S.μ ≤ (i:ℝ)) :
    G.PairSource S M p R R (window f i) ω := by
  have h₀ := zero_lt_one.trans_le hr
  obtain ⟨_,hc⟩ := hf.applied (fun x => (hB x).1)
  have he (z : Point 2) (hz : ‖z‖ ≤ (i:ℝ)+1) : window f i z = f z := by
    rw [window,cut_one (by positivity) hz,mul_one]
  refine ⟨⟨(hc i).compact.choose_spec.1.compact,fun y => ⟨(hc i).2 y,?_⟩⟩,
    h₀.le,fun z hz y hy => ?_,fun z hz => ⟨?_,hw _ hz⟩⟩
  · exact (mul_le_of_le_one_right (hB y).1 (cut_mem _ _).2).trans (hB y).2
  · have hy' : ‖y‖ ≤ (i:ℝ)+1 := (norm_le_norm_sub_add y (G.position z)).trans
      (by rw [← dist_eq_norm]; exact add_le_add (hy.trans hi) hz)
    rw [he y hy',he _ (hz.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
    exact hh _ hz _ hy
  have hl := (exp_le_exp.mp ((hw _ hz).trans_eq (exp_log h₀).symm)).trans hm
  exact le_of_mul_le_mul_left (by linarith only [hl] :
    p * |ω (G.position z)| ≤ p*(M/2)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near
end
