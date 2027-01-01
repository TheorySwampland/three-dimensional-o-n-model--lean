module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Reading

/-! Choose a common accuracy and exponent before specifying the physical sample, so both annuli have uniform estimates. -/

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

open Real Filter
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Letter.Restart (Repeated)
open Meet.Terminal (rule)
open Reference
open Survey (thickness)
open Block (region width)


def Quartic (ν : ProbabilityMeasure Ω) (δ : ℝ) (j : ℕ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L : ℕ} (P : Sensor A 0 L), P.Small (thickness 4 j) (domain (thickness 4 j)) δ →
    Transfer.Estimate ν (Transfer.likelihood P ((thickness 4 j)/2) (thickness 4 j)) (region 0 L (box ((thickness 4 j)/2)))
      (region 0 L (domain (thickness 4 j))) (exp (-((j:ℝ)^2)))

structure Aperture (ν : ProbabilityMeasure Ω) (δ : ℝ) (k n₀ j : ℕ) : Prop where
  large : 80 ≤ (thickness 4 j)
  reserve : 4*n₀ ≤ (thickness 4 j)
  thin : Quartic ν δ j
  thick : Twin ν δ k n₀ j

theorem aperture (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k n₀ : ℕ, 0 < k ∧ ∀ᶠ j : ℕ in atTop, Aperture ν δ k n₀ j := by
  obtain ⟨η,B,b,hη,hB,hb,hthin⟩ := Transfer.annulus ν hν
  obtain ⟨δ,hδ,k,n₀,hk,hthick⟩ := twin hν
  refine ⟨min η δ,lt_min hη hδ,k,n₀,hk,?_⟩
  filter_upwards [hthick,Transfer.allowance 1 hB hb,eventually_ge_atTop 80,
    eventually_ge_atTop (4*n₀)] with j ht ha hj hn
  have he : j^3 ≤ (thickness 4 j) := by
    rw [thickness,max_eq_right (show 1 ≤ j by omega)]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hu : j ≤ (thickness 4 j) := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans he
  refine ⟨hj.trans hu,hn.trans hu,?_,?_⟩
  · intro A _ _ _ L P hp X Z hx hz h₁ h₂ h₃
    have he' := ha (thickness 4 j) he
    rw [pow_one] at he'
    exact (hthin P (Nat.div_le_self ..)
      (fun v hv => (hp v hv).trans (min_le_left _ _)) X Z hx hz h₁ h₂ h₃).trans he'
  intro A _ _ _ L H P u o r hh hp
  exact ht P u o hh (fun v hv => (hp v hv).trans (min_le_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
