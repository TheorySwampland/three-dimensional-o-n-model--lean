module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Law

/-! The separated selection bound on the true angular law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics NonGaussian
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem crowded_draw {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Reference.Sensor Ω A) (I : Finset Site)
      (V : Site → Finset Site) (E : ∀ i, Set (↥(V i) → A))
      (o : Site → Site) (r : Site → ℕ) (R p : ℝ) (K : ℕ), 0 ≤ p →
      (∀ i ∈ I, 1 ≤ r i) →
      (∀ P : Finset Site, P ⊆ I → (P : Set Site).Pairwise (fun x y => R ≤ dist x y) →
        (P : Set Site).PairwiseDisjoint V ∧
          (P : Set Site).PairwiseDisjoint (fun i => move (o i) (box (4 * r i)))) →
      (∀ i ∈ I, DependsOn (localMass U (V i) (E i)) (move (o i) (box (r i)) : Set Site)) →
      (∀ i ∈ I, (∫ σ, localMass U (V i) (E i) σ
        ∂(free (move (o i) (box (4 * r i)))).toMeasure) ≤ p) →
      (U.draw ν).toMeasure.real (crowded I R K (fun i => cylinder (V i) (E i))) ≤
        ((I.card : ℝ) * (C * p)) ^ K := by
  obtain ⟨C, hC, hprod⟩ := Network.Box.measurable_law
  refine ⟨C, hC, fun U I V E o r R p K hp hr hsep hsupport hlocal => ?_⟩
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  apply crowded_bound _ (mul_nonneg hC₀ hp)
  intro P hPI hK hP
  obtain ⟨hv, hbox⟩ := hsep P hPI hP
  let F (i : Site) := localMass U (V i) (E i)
  have hunit (i : Site) (σ : Ω) : F i σ ∈ Set.Icc (0 : ℝ) 1 := localMass_unit U _ _ _
  rw [draw_product U ν P V E hv]
  calc
    _ ≤ C ^ P.card * ∏ i ∈ P, ∫ σ, F i σ ∂(free (move (o i) (box (4 * r i)))).toMeasure :=
      hprod hν P o r (fun i hi => hr i (hPI hi)) hbox F
        (fun i _ => localMass_measurable U (V i) (E i)) (fun i _ σ => (hunit i σ).1)
        (fun i _ => ⟨1, fun σ => (hunit i σ).2⟩) (fun i hi => hsupport i (hPI hi))
    _ ≤ C ^ P.card * ∏ _i ∈ P, p := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC₀ _)
      exact prod_le_prod₀ (fun i _ => integral_nonneg (fun σ => (hunit i σ).1))
        (fun i hi => hlocal i (hPI hi))
    _ = _ := by rw [prod_const, ← mul_pow, hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
