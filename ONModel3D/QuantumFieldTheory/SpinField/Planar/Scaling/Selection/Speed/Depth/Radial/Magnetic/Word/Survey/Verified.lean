module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Barrier

/-! The two screens require only one smallness threshold on the
physical visit tolerance. It is independent of the alphabet,
block radix, stationary model and subsequent table choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open StatisticalMechanics NonGaussian Critical MeasureTheory
open Letter.Packet.Field (Model)
open Meet.Restart.Tagged (Visits)
open Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Seed (Stencil)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Profile (Realizes)

def Verified {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) :=
  Exterior.Protect v ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Cross.Screen v C c

theorem verified {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [StandardBorelSpace A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)
      {η : ℝ}, η ≤ δ → Visits ν η v.interior v.q → Verified v := by
  obtain ⟨δ,hδ,h⟩ := Ring.barrier hν ht
  obtain ⟨ε,C,c,hε,hC,hc,H⟩ := Cross.screen hν ht
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro A _ _ _ _ m Q Δ v η hη hv
  exact ⟨Exterior.protection (h v (le_trans hη (min_le_left ..)) hv),
    C,c,hC,hc,H v (le_trans hη (min_le_right ..)) hv⟩

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ ε : ℝ} {m r q g : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem Verified.accurate (h : Verified v) (hg : 0 < g) (he : 0 ≤ ε) (hε : 8 ≤ (g:ℝ)*ε)
    (φ : Terminal.Arc (Fin r)) (ha : IsLocalHom φ) (ρ) (hr : Realizes ρ φ) (M)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (q : ℕ) (D : Stencil q) (hD : D.Separate ε) :
    Accurate v g 4 D ρ (Seed.source a) M := by
  obtain ⟨hp,C,c,hC,hc,hs⟩ := h
  refine Survey.accurate a hr ha hk hg (D.injective he hD) ?_
  intro B hB
  filter_upwards [resolve hr ha hk hC hs hg (d := Tag.mark)
    (fun t x => (Tag.abs_mark t x).le) hc hp he hε D hD
      (entry v.system v.W 0 0)⁻¹ hB] with j hj u i _
  exact hj u i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
