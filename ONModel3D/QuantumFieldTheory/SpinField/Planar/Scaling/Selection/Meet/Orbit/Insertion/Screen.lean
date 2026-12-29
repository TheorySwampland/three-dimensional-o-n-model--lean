module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Passing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Visibility
import Mathlib.Tactic.Ring

/-! A separated conditional product has a small first moment.
We clip the near factor at the exponential of half the gap cost.
The result uses its fourth moment and the remote second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Gap.Report (Test)

/-- The actual reading in the larger window is compared to a
near-window reading times the remote reading in the larger one. -/
def Screen (e : Estimates hk) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {l n j N : ℕ}, l+16 ≤ n → 17 ≤ n → n ≤ j → j ≤ N →
    ∀ (f g : regular hk), Supported (box (combine l r)) f →
      Supported (box (combine N r) \ box (combine n r)) g →
      moment 1 (defect e n j f g) ≤
        (C * (1 + (n:ℝ)) + 2 * moment 4 f ^ 2) * Real.exp (-(c * ((n:ℝ)-l))) * moment 2 g

theorem screen (hc : Mixing.Interior K) (e : Estimates hk)
    {C c : ℝ} (hC : 0 < C) (hc' : 0 < c)
    (h : ∀ {l n j N : ℕ}, l+16 ≤ n → 17 ≤ n → n ≤ j → j ≤ N →
      ∀ {B : ℝ} {a : Word A (combine l r) → ℝ}, Test a B →
        let μ := paired hc q
        let H := a ∘ Tree.word (combine l r) (Prod.fst : (Site → A) × (Site → A) → Site → A)
        (∫ x, |(μ[H | extendedInfo A r n j N]) x - (μ[H | windowInfo A n]) x|^2 ∂μ) ≤
          (C * (1 + (n:ℝ)) * Real.exp (-(c * ((n:ℝ)-l))) * B)^2) :
    Screen e := by
  refine ⟨C,c/2,hC,half_pos hc',?_⟩
  intro l n j N hl hn hj hN f g hf hg
  let T := Real.exp (c/2 * ((n:ℝ)-l))
  have hT : 0 < T := Real.exp_pos _
  obtain ⟨a,ha⟩ := hf.word
  have hb : Test (cut T ∘ a) T :=
    ⟨measurable_of_finite _,fun x => cut_le hT (a x)⟩
  have hnear := h hl hn hj hN hb
  let μ := paired hc q
  let H := (cut T ∘ a) ∘ Tree.word (combine l r) (Prod.fst : (Site → A) × (Site → A) → Site → A)
  let F := cut T ∘ ⇑f.val ∘ (Prod.fst : (Site → A) × (Site → A) → Site → A)
  have hy : F =ᵐ[μ] H := ((first hc q).quasiMeasurePreserving.ae_eq_comp ha).fun_comp (cut T)
  have hu := condExp_congr_ae (m := extendedInfo A r n j N) hy
  have hv := condExp_congr_ae (m := windowInfo A n) hy
  have hz : (∫ x, |(μ[F | extendedInfo A r n j N]) x - (μ[F | windowInfo A n]) x|^2 ∂μ) ≤
      (C * (1 + (n:ℝ)) * Real.exp (-(c * ((n:ℝ)-l))) * T)^2 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hnear
    filter_upwards [hu,hv] with x hu' hv'
    exact congrArg (fun z : ℝ => |z|^2) (congrArg₂ (· - ·) hu' hv')
  refine (defect_bound hc e n j N hf hg (window_mono hj)
    (visible hc hj hN hg) hT (by positivity) hz).trans_eq ?_
  have he : Real.exp (-(c * ((n:ℝ)-l))) * T = T⁻¹ := by
    unfold T
    rw [← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  rw [mul_assoc (C * (1+(n:ℝ))),he,Real.exp_neg]
  change _ = _ * T⁻¹ * _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
