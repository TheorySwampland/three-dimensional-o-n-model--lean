module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Signed.Small

/-! Translate the same checked test to each site of the actual letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def badAt (p q : Letters A) (m : ℕ) (T : Word A m → ℝ) (θ t : ℝ) (i : Site) :
    Set (↥(StatisticalMechanics.move i (box m)) → A) :=
  (fun y => y ∘ moveIndex i (box m)) ⁻¹' badWord p q m T θ t

private theorem shifted_bad_mass {P p q : Letters A} (hP : Homogeneous P)
    (m : ℕ) (T : Word A m → ℝ) (θ t : ℝ) (i : Site) :
    P.toMeasure.real (cylinder (StatisticalMechanics.move i (box m)) (badAt p q m T θ t i)) =
      P.toMeasure.real (cylinder (box m) (badWord p q m T θ t)) := by
  let V := cylinder (α := fun _ : Site => A) (box m) (badWord p q m T θ t)
  have hV : MeasurableSet V :=
    (Set.toFinite (badWord p q m T θ t)).measurableSet.preimage (measurable_restrict (box m))
  have hmap : P.toMeasure.map (Reference.shift i) = P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hP i)
  calc
    _ = P.toMeasure.real (Reference.shift i ⁻¹' V) := rfl
    _ = (P.toMeasure.map (Reference.shift i)).real V := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply (measurable_shift _) hV]
    _ = _ := by rw [hmap]

theorem signed_site (a J : ℕ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ δ > (0 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ δ → ∀ {p q : Letters A} {m : ℕ} {θ : ℝ},
      Homogeneous p → Homogeneous q → Real.log 2 ≤ θ →
      distance 2 a p q ≤ d → 1 + (m : ℝ) ≤ M * (1 - Real.log d) ^ J →
      ∀ T : Word A m → ℝ,
        (∑ x ∈ univ.filter (checked p q m), entries q (box m) x * |T x|) ≤ C * d →
      ∀ i : Site,
        let V := cylinder (StatisticalMechanics.move i (box m)) (badAt p q m T θ (Real.sqrt d) i)
        p.toMeasure.real V ≤ d ^ (3 / 8 : ℝ) ∧ q.toMeasure.real V ≤ d ^ (3 / 8 : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := signed_small (A := A) a J hC hM
  refine ⟨δ, hδ, fun {d} hd hd' {p q m θ} hp hq hθ hdist hm T hT i => ?_⟩
  have hb := h hd hd' hθ hdist hm T hT
  dsimp only
  rw [shifted_bad_mass hp, shifted_bad_mass hq]
  exact ⟨(le_add_of_nonneg_right measureReal_nonneg).trans hb,
    (le_add_of_nonneg_left measureReal_nonneg).trans hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
