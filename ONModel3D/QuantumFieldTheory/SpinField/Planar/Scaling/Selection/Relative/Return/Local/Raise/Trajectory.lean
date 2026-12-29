module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! The transpose of a finite translation preserves each energy band
and is the identity modulo the band one unit below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {b : Space G Δ}

private theorem primitive (hf : FiniteDimensional ℝ (Band G Δ (d-1)))
    (b : Space G Δ) {W : ℝ → Space G Δ} (hw : Continuous W)
    (hW : ∀ t, W t ∈ Band G Δ (d-1)) :
    ∃ F : ℝ → Space G Δ, F 0 = b ∧ (∀ t, HasDerivAt F (W t) t) ∧
      ∀ t, F t - b ∈ Band G Δ (d-1) := by
  let B := Band G Δ (d-1)
  let : FiniteDimensional ℝ B := hf
  let : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  let g : ℝ → B := fun t => ⟨W t,hW t⟩
  have hg : Continuous g := hw.subtype_mk _
  let P := fun t => ∫ r in (0:ℝ)..t, g r
  have hP (t) : HasDerivAt P (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine ⟨fun t => b + B.subtypeL (P t),?_,fun t => ?_,fun t => ?_⟩
  · simp [P]
  · exact (B.subtypeL.hasFDerivAt.comp_hasDerivAt t (hP t)).const_add b
  · rw [add_sub_cancel_left]
    exact (P t).property

theorem trajectory (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : ∀ p, FiniteDimensional ℝ (Band G Δ p)) (h : b ∈ Band G Δ d) (v : Point 2)
    (k : ℕ) (hd : d ≤ (k : ℝ)) :
    ∃ F : ℝ → Space G Δ, Continuous F ∧ (∀ t, F t - b ∈ Band G Δ (d-1)) ∧
    ∀ {n : ℕ} (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      (∀ i, ∀ t : ℝ, x i + t • v ≠ 0) →
      (∀ i, Interaction.radius (x i) + Interaction.radius v < 1) →
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        ⟪b,state G Δ l (x + t • fun _ => v)⟫_ℝ = ⟪F t,state G Δ l x⟫_ℝ := by
  induction k generalizing b d with
  | zero =>
    have hlow := low_primary hc hb (transverse_bound hc hb) h (by simp only [Nat.cast_zero] at hd; linarith)
    refine ⟨fun _ => b,continuous_const,fun _ => by simp,?_⟩
    intro n l x hi ha hr t ht
    refine agree (f := fun u : ℝ => ⟪b,state G Δ l (x + u • fun _ => v)⟫_ℝ)
      (g := fun _ => ⟪b,state G Δ l x⟫_ℝ) (by simp) ?_ ht
    intro u hu
    have hl := path_deriv (b := b) (w := 0) hc l hi ha hr
      (fun z hz => by rw [hlow.translated l hz v,inner_zero_left]) hu
    rw [inner_zero_left] at hl
    exact hl.sub_const _
  | succ k ih =>
    obtain ⟨w,hw,hl⟩ := lowers hc hb h v
    obtain ⟨W,hcW,hW,he⟩ := ih hw (by rw [Nat.cast_succ] at hd; linarith)
    obtain ⟨F,hF₀,hF,hF'⟩ := primitive (hf _) b hcW fun t => by
      have h' : W t - w ∈ Band G Δ (d-1) :=
        band_mono (by linarith : d-1-1 ≤ d-1) (hW t)
      simpa only [sub_add_cancel] using Submodule.add_mem _ h' hw
    refine ⟨F,continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt,hF',?_⟩
    intro n l x hi ha hr t ht
    refine agree (f := fun u : ℝ => ⟪b,state G Δ l (x + u • fun _ => v)⟫_ℝ)
      (g := fun u => ⟪F u,state G Δ l x⟫_ℝ) (by simp [hF₀]) ?_ ht
    intro u hu
    have hp := (path_deriv hc l hi ha hr (hl l) hu).sub
      ((hF u).inner ℝ (hasDerivAt_const u (state G Δ l x)))
    rw [inner_zero_right,zero_add,he l x hi ha hr u hu,sub_self] at hp
    exact hp

theorem translate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : ∀ p, FiniteDimensional ℝ (Band G Δ p)) (h : b ∈ Band G Δ d) (v : Point 2) :
    ∃ b' : Space G Δ, b' - b ∈ Band G Δ (d-1) ∧
    ∀ {n : ℕ} (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      (∀ i, ∀ t : ℝ, x i + t • v ≠ 0) →
      (∀ i, Interaction.radius (x i) + Interaction.radius v < 1) →
        ⟪b,state G Δ l (x + fun _ => v)⟫_ℝ = ⟪b',state G Δ l x⟫_ℝ := by
  obtain ⟨k,hk⟩ := exists_nat_gt d
  obtain ⟨F,_,hF,he⟩ := trajectory hc hb hf h v k hk.le
  refine ⟨F 1,hF 1,?_⟩
  intro n l x hi ha hr
  simpa only [one_smul] using he l x hi ha hr 1 ⟨zero_le_one,le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
