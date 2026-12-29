module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Reader
import Mathlib.Tactic.Linarith

/-! Keep a common gap from the cell boundary. Only children whose
entire half-cell lies in the designated region may affect a letter.
Discard the private draws at every other address by marginalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Critical Recovery.Smooth.Exterior QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a : ℝ} {U : Reader A}

def Inside (U : Reader A) (a : ℝ) : Prop :=
  ∀ b, Measurable[information (core a)] (fun ω => (U.law ω).mass b)

theorem Inside.tight (h : Inside U a) (ha : a ≤ 1/2) : Meet.Restart.Tight U :=
  fun b => (h b).mono (information_mono fun _ hx => le_trans hx ha) le_rfl

def Margin (K : Channel (width m) A) (a : ℝ) : Prop :=
  ∀ w y, (∀ d : ↥K.cell, ‖d.val‖ + 1/2 ≤ (width m:ℝ)*a → w d = y d) → K.rule w = K.rule y

abbrev Inner (K : Channel (width m) A) (a : ℝ) :=
  {d : ↥K.cell // ‖d.val‖ + 1/2 ≤ (width m:ℝ)*a}

theorem Margin.restrict [Nonempty A] (h : Margin K a) :
    ∃ D : (Inner K a → A) → Law A, ∀ f : ↥K.cell → Law A,
      (Law.array f).bind K.rule = (Law.array fun d : Inner K a => f d.val).bind D := by
  let D := fun v : Inner K a → A => K.rule fun d =>
    if hd : ‖d.val‖ + 1/2 ≤ (width m:ℝ)*a then v ⟨d,hd⟩ else Classical.arbitrary A
  have he : K.rule = fun w => D (w ∘ Subtype.val) := by
    funext w
    apply h
    intro d hd
    simp only [dite_eq_left hd,Function.comp_apply]
  refine ⟨D,fun f => ?_⟩
  rw [he]
  exact Sensor.restrict f Subtype.val Subtype.val_injective D

theorem placed (hu : Meet.Restart.Tight U) (Δ : ℝ) (d : Site)
    (hd : ‖d‖ + 1/2 ≤ (width m:ℝ)*a) (b : A) :
    Measurable[information (core a)] (fun ω => (U.sensor.read (Sensor.D Δ m ω) d).mass b) := by
  suffices h : @Measurable (Field 2) (Field 2) (information (core a)) (information (core (1/2)))
      (fun ω => (Sensor.D Δ m ω).comp (Reference.translate d)) from (hu b).comp h
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information (core a)
  apply Measurable.of_eval
  intro f
  refine Measurable.const_mul (evaluate (U := core a)
    (f := Dilation.pull (Recovery.Letter.Restart.wide m) (Reference.translate d f.val)) ?_) _
  intro x hx
  change f.val ((width m:ℝ) • x - embed d) = 0
  apply f.property
  change ¬ ‖(width m:ℝ) • x - embed d‖ ≤ 1/2
  have hb := norm_le_norm_sub_add ((width m:ℝ) • x) (embed d)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),embed_norm] at hb
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hx)
    (Nat.cast_pos.mpr (width_pos m) : 0 < (width m:ℝ))
  linarith only [ht,hb,hd]

theorem Margin.step (h : Margin K a) (hu : Meet.Restart.Tight U) (Δ : ℝ) :
    Inside (Sensor.step Δ K U) a := by
  let _ := (U.law 0).nonempty
  obtain ⟨D,hD⟩ := h.restrict
  intro b
  simp only [Sensor.step,hD]
  refine Finset.measurable_sum _ fun v _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_prod _ fun d _ => placed hu Δ d.val.val d.property (v d)

theorem Margin.iterate (h : Margin K a) (ha : a ≤ 1/2) (hu : Meet.Restart.Tight U)
    (Δ : ℝ) (n : ℕ) : Inside ((Sensor.step Δ K)^[n+1] U) a := by
  induction n with
  | zero => exact h.step hu Δ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.step (ih.tight ha) Δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
