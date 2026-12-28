module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Increment

/-! Ordinary magnetic observables of the physical Gaussian grid. All
three Taylor terms at every dyadic cutoff use the same conformal law,
including the two external magnetic probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) : RegularLaw μ :=
  RegularLaw.of_limit (law_regular hν hS z) h.convergence

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (ψ : RealTest) (hψ : HasCompactSupport ⇑ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Spacing) (x : Point 2) (f g : RealTest) (n : ℕ) (j : Fin 3),
      let Y := Sensor.increment W H k hk Δ a x μ ψ n j
      Y ∈ localSpace μ x (203*a.val*2^n) ∧
        Symmetry (regular hν hS h).products x f g j Y ∧
        ‖Y‖ ≤ C * a.val⁻¹^3 * (a.val*2^n)^j.val * (2^n)^24 := by
  have hm := regular hν hS h
  obtain ⟨A,L,hs⟩ := Taylor.smooth hψ
  let v (j : Fin 3) := Sensor.price W k μ A L j
  obtain ⟨D,hD⟩ := Finite.exists_le v
  refine ⟨2*(|D|+1),by positivity,fun a x f g n j => ?_⟩
  obtain ⟨hy,hc,hb⟩ := Sensor.increment_initial W H k hk a x hm h.reconstruction
    h.dilation h.internal hs f g n j
  refine ⟨hy,hc,hb.trans ?_⟩
  have ha : 0 < a.val := a.property
  have he : Sensor.price W k μ A L j ≤ |D|+1 :=
    (hD j).trans ((le_abs_self D).trans (le_add_of_nonneg_right one_pos.le))
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
