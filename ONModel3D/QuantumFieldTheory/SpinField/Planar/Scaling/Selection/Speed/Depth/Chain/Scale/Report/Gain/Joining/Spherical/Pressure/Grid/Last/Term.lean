module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Coefficient
import Mathlib.Tactic.Positivity

/-! The empty family contributes the unit. Every other term of the finite
terminal polynomial vanishes at the origin and has a uniform linear bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed test test_embed test_norm)
open Network Network.Flow
open Spherical.Projection.Registration (Model complexify)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p B R C L : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "ρ" => (1/(n:ℝ))

set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 140000
variable (M : Model F) (T : Table.Map Graph) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "Q₀" => (family (M := M) (ha := ha) (E := E) (b := b) (p := p) (k := k))
local notation "Q₁" => (coefficient (M := M) (ha := ha) (E := E) (b := b) (p := p) (k := k))
def term (t : Finset (Finset (Cell n))) (z : Hull (V₀)) : ℂ :=
  if h : t.Nonempty then
    let : Nonempty ↥t := h.to_subtype
    (Q₁) t T (fun _ => z)
  else 1

theorem analytic_term (t : Finset (Finset (Cell n))) (z : Hull (V₀)) :
    AnalyticAt ℂ (term M T b p k t) z := by
  by_cases h : t.Nonempty
  · let : Nonempty ↥t := h.to_subtype
    have he : (term M T b p k t : Hull (V₀) → ℂ) =
        fun y => (Q₁) t T (fun _ => y) := funext fun _ => dite_eq_left h
    rw [he]
    exact ((Q₁) t T).analyticAt.comp
      (AnalyticAt.pi (f := fun _ : t => id) (fun _ => analyticAt_id))
  have he : (term M T b p k t : Hull (V₀) → ℂ) = fun _ => 1 :=
    funext fun _ => dite_eq_right h
  rw [he]
  exact analyticAt_const

theorem term_bound (hb : 0 < b) (hp : 0 ≤ p) (hT : ‖T‖ ≤ B)
    (t : Finset (Finset (Cell n))) {z : Hull (V₀)} (hz : ‖z‖ ≤ 1) :
    ‖term M T b p k t z - (if t.Nonempty then 0 else 1)‖ ≤ B*4^t.card*‖z‖ := by
  have h₀ := (norm_nonneg _).trans hT
  by_cases h : t.Nonempty
  · let : Nonempty ↥t := h.to_subtype
    rw [term,dite_eq_left h,ite_eq_left h,sub_zero]
    refine (((Q₁) t T).le_opNorm (fun _ => z)).trans ?_
    rw [prod_const,card_univ,Fintype.card_coe]
    exact mul_le_mul
      (coefficient_bound (M := M) (ha := ha) (E := E) (k := k) (T := T) hb hp t hT)
      (pow_le_of_le_one (norm_nonneg _) hz (card_pos.mpr h).ne') (by positivity) (by positivity)
  rw [term,dite_eq_right h,ite_eq_right h,sub_self,norm_zero]
  positivity

theorem term_real (hn : 0 < n) (ht : Convolution.Symmetric M ρ T)
    (h₀ : Convolution.read M ρ T ht 1 = 1)
    (t : Finset (Finset (Cell n))) (x : V₀) :
    term M T b p k t (embed _ x) =
      (Convolution.read M ρ T ht
        (∏ i ∈ t, Reading.unscale M ρ hn b p k i (Record.coordinate i x)) : ℂ) := by
  by_cases h : t.Nonempty
  · let : Nonempty ↥t := h.to_subtype
    rw [term,dite_eq_left h]
    exact coefficient_real (M := M) (b := b) (p := p) (k := k) (T := T)
      (ha := ha) (t := t) hn ht x
  rw [term,dite_eq_right h,not_nonempty_iff_eq_empty.mp h,prod_empty,h₀,Complex.ofReal_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
