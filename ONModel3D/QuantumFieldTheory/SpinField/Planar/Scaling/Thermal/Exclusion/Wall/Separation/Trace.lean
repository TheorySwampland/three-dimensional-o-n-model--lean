module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cylinder
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Projective

/-! Recovering magnetic face traces from volume windows. Convergence
in probability is used separately for each real trace under each of
the two laws. No simultaneous exceptional set over the whole index
family is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → I → ℝ} {Y : Ω' → I → ℝ}
  {T : Ω → J → ℝ} {T' : Ω' → J → ℝ}

theorem joint_ae [IsFiniteMeasure P] {S : Ω → J → ℝ}
    (hS : Measurable S) (hT : Measurable T) (h : ∀ j, ∀ᵐ ω ∂P, S ω j = T ω j) :
    P.map S = P.map T := by
  let F := fun s : Finset J => (P.map T).map (s.restrict (π := fun _ => ℝ))
  have hF : IsProjectiveLimit (α := fun _ => ℝ) (P.map T) F := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hF
  intro s
  have hr := s.measurable_restrict (X := fun _ => ℝ)
  unfold F
  rw [Measure.map_map hr hS, Measure.map_map hr hT]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun j : s => h j)] with ω hw
  exact funext hw

private theorem extract {U : Ω → ℝ} {V : Ω' → ℝ} {a : ℕ → I}
    (h : TendstoInMeasure P (fun n ω => X ω (a n)) atTop U)
    (h' : TendstoInMeasure Q (fun n ω => Y ω (a n)) atTop V) :
    ∃ g : (I → ℝ) → ℝ, Measurable g ∧
      (∀ᵐ ω ∂P, g (X ω) = U ω) ∧ (∀ᵐ ω ∂Q, g (Y ω) = V ω) := by
  obtain ⟨u,hu,h₁⟩ := h.exists_seq_tendsto_ae
  obtain ⟨v,hv,h₂⟩ := (h'.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨fun x => limsup (fun n => x (a (u (v n)))) atTop,
    Measurable.limsup (fun _ => measurable_pi_apply _), ?_, ?_⟩
  · exact h₁.mono fun ω hw => (hw.comp hv.tendsto_atTop).limsup_eq
  · exact h₂.mono fun ω hw => hw.limsup_eq

/-- A family of face labels that is mutually singular under the two laws
remains distinguishable from the volume windows used to recover it. -/
theorem trace_singular [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) (hT' : Measurable T')
    (hs : (P.map T).MutuallySingular (Q.map T'))
    (ha : ∀ j, ∃ a : ℕ → I,
      TendstoInMeasure P (fun n ω => X ω (a n)) atTop (fun ω => T ω j) ∧
      TendstoInMeasure Q (fun n ω => Y ω (a n)) atTop (fun ω => T' ω j)) :
    (P.map X).MutuallySingular (Q.map Y) := by
  choose a h₁ h₂ using ha
  choose g hg he he' using fun j => extract (h₁ j) (h₂ j)
  let G := fun x j => g j x
  have hG : Measurable G := Measurable.of_eval hg
  have hp : (P.map X).map G = P.map T := by
    rw [Measure.map_map hG hX]
    exact joint_ae (hG.comp hX) hT he
  have hq : (Q.map Y).map G = Q.map T' := by
    rw [Measure.map_map hG hY]
    exact joint_ae (hG.comp hY) hT' he'
  rw [← hp, ← hq] at hs
  refine ⟨G ⁻¹' hs.nullSet, hG hs.measurableSet_nullSet, ?_, ?_⟩
  · rw [← Measure.map_apply hG hs.measurableSet_nullSet]
    exact hs.measure_nullSet
  · rw [← Set.preimage_compl, ← Measure.map_apply hG hs.measurableSet_nullSet.compl]
    exact hs.measure_compl_nullSet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
