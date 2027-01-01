module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Seminorm

/-! Both angular laws see the same bounded replacement, formed by conditioning the point prediction on the original thick report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Recovery.Layer.Band.Tree (outer panel)
open Transfer (placed residual Interior)
open Block (region)
variable {A : Type} [Fintype A] [Fintype I] {m n L r : ℕ}
    (e : I ≃ (↥(outer m n) → A)) (Q : Sensor A 0 L) (o : Site)


theorem wall (ν : ProbabilityMeasure Ω) {μ : ProbabilityMeasure Ω}
    (hw : PreservesWall μ r) (hg : Test G C) (hc : 0 < C)
    (he : ∑ i, wallReading μ
      (residual e Q o (fluctuation ν (placed e Q o) G C) i) r ≤ D) :
    wallReading μ (value (placed e Q o) (forecast ν (placed e Q o) G) - G) r ≤ C * D := by
  rw [residual_sum e Q o ν G hc,wallReading_smul,abs_neg,abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left ((hw.sum_le ?_).trans he) hc.le
  intro i _
  exact ((placed_test e Q o i).mul (fluctuation_test ν
    (placed_test e Q o) (placed_nonneg e Q o) hg hc i)).integrable _

open Real Filter

theorem physical (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K n₀ : ℕ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {L H : ℕ} (P : Sensor A 0 L) (u o : Site) {r : ℕ},
      j^K ≤ H → P.Small H (domain H) δ → n₀ ≤ r → 0 < r →
      region o L (box H) ⊆ box (r-1) →
      ∀ {G : Observable} {C : ℝ}, Test G C → 0 < C →
      DependsOn G (region o L (box (H/2)) : Set Site) →
      let W := placed (Survey.position u H) P o
      let g := forecast ν W G
      (∀ i, |g i| ≤ C) ∧ wallReading ν (value W g - G) r ≤ C * exp (-((j:ℝ)^2)) ∧
        wallReading (freeCube r) (value W g - G) r ≤ C * exp (-((j:ℝ)^2)) := by
  obtain ⟨δ,hδ,K,n₀,hK,h⟩ := Transfer.ring hν
  refine ⟨δ,hδ,K,n₀,hK,?_⟩
  filter_upwards [h] with j hj A _ _ _ L H P u o r hH hp hn hr hu G C hg hc hs
  let e := Survey.position (A := A) u H
  obtain ⟨h₁,h₂⟩ := hj P u o hH hp hn le_rfl _
    (interior e P o ν hr hu hg hc hs)
  exact ⟨forecast_bound ν (placed_test e P o) (placed_nonneg e P o) hg hc,
    wall e P o ν (preservesWall_state hν _) hg hc h₁,
    wall e P o ν (wallKernel_preserves hr) hg hc h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
