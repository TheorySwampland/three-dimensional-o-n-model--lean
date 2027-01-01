module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Forecast

/-! The forecast of an inner field has the support and centering required by the true shifted annulus. -/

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


omit [Fintype I] in
theorem placed_nonneg (i : I) (σ : Ω) : 0 ≤ placed e Q o i σ :=
  ((panel Q (outer m n) (StatisticalMechanics.shift o σ)).positive (e i)).le

theorem placed_total (σ : Ω) : ∑ i, placed e Q o i σ = 1 := by
  let p := panel Q (outer m n) (StatisticalMechanics.shift o σ)
  exact (e.sum_comp p.mass).trans p.total

theorem placed_test (i : I) : Test (placed e Q o i) 1 := by
  refine ⟨Transfer.placed_measurable e Q o i,fun σ => ?_⟩
  rw [abs_of_nonneg (placed_nonneg e Q o i σ)]
  exact (single_le_sum (f := fun l => placed e Q o l σ)
    (fun l _ => placed_nonneg e Q o l σ) (mem_univ i)).trans_eq (placed_total e Q o σ)

theorem interior (ν : ProbabilityMeasure Ω)
    (hr : 0 < r) (hu : region o L (box n) ⊆ box (r-1))
    (hg : Test G C) (hc : 0 < C) (hs : DependsOn G (region o L (box m) : Set Site)) :
    Transfer.Interior e ν Q o (fluctuation ν (placed e Q o) G C) r := by
  refine ⟨hr,hu,fun _ σ τ h => ?_,fluctuation_test ν (placed_test e Q o)
    (placed_nonneg e Q o) hg hc,fluctuation_zero ν (placed_test e Q o)
      (placed_nonneg e Q o) hg⟩
  rw [fluctuation,fluctuation,hs h]

def value (Y : I → Observable) (f : I → ℝ) : Observable :=
  fun σ => ∑ i, Y i σ * f i

theorem residual_sum (ν : ProbabilityMeasure Ω) (G : Observable) (hc : 0 < C) :
    value (placed e Q o) (forecast ν (placed e Q o) G) - G =
      (-C) • ∑ i, residual e Q o (fluctuation ν (placed e Q o) G C) i := by
  funext σ
  simp only [Pi.sub_apply,value,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Transfer.residual,fluctuation,
    ← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,placed_total e Q o σ,one_mul]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
