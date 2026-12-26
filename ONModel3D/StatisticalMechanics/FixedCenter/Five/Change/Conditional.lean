module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Product
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Support

/-! Area inequality for the reference replica stack at fixed Gaussian readings.
The two noise levels are supplied by the same channel assignment as the
posterior sampling law. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory Set Transport
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℝ} {f : (ι → ℝ) → ℝ}
  {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {σ b : ℝ}

theorem conditional_density (hp : HasDensity (Icc 0 d) f μ)
    (γ : κ → Bool) (hσ : 0 < σ) (A : Signal ι) :
    HasDensity (Icc (0 : Stack κ ι) (fun p => d p.2))
      (fun x => ∏ a, Heat.postDensity f μ (scale γ σ a) (reading γ A a) (replica x a))
      (conditional μ γ σ A) := by
  let ν (a : Option κ) := Heat.post μ id (scale γ σ a) (reading γ A a)
  have : ∀ a, IsProbabilityMeasure (ν a) :=
    fun a => Heat.probability_post μ measurable_id (scale_pos γ hσ a) _
  exact stack_density κ (ν := ν) fun a => Heat.hasDensity_post hp (scale_pos γ hσ a) _

theorem ae_encode_conditional (hp : HasDensity (Icc 0 d) f μ) (hd : ∀ i, 0 < d i)
    (hb : 0 < b) (γ : κ → Bool) (hσ : 0 < σ) (A : Signal ι) {P : Stack κ ι → Prop}
    (h : ∀ᵐ z, P z) :
    ∀ᵐ x ∂conditional μ γ σ A, P (Coordinate.encode b (fun p => d p.2) x) := by
  have h1 := conditional_density hp γ hσ A
  have h2 := Coordinate.map_encode_absolutelyContinuous (d := fun p : Option κ × ι => d p.2)
    hb (fun p => hd p.2)
    h1.absolutelyContinuous h1.ae_interior
  exact ae_of_ae_map (Coordinate.measurable_encode _ _).aemeasurable (h2.ae_le h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Replica
open Split (Box base base_weight)
open Linear (replica)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E]
  {b σ : ℝ} {d : ι → ℝ} {T : Stack κ ι → Stack κ ι}

/-- The observable on the original replica after the shift, with the change
in reference log density and the log Jacobian. -/
def test (u v : E → ι) (J : E → ℝ) (b : ℝ) (d : ι → ℝ) (γ : κ → Bool) (σ : ℝ)
    (T : Stack κ ι → Stack κ ι) (U : (ι → ℝ) → ℝ) (ω : Sample κ ι) : ℝ :=
  transform b (fun p => d p.2) T (Tangent.H u v J b d (scale γ σ) (reading γ ω.2))
    (fun w => U (replica w none)) ω.1

variable [DecidableEq κ] [DecidableEq ι]

theorem Motion.conditional (hT : Motion T) (u v : E → ι) (J : E → ℝ)
    (hb : 0 < b) (hd : Box d) (γ : κ → Bool) (hσ : 0 < σ) (A : Signal ι)
    (U : (ι → ℝ) → ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (test u v J b d γ σ T U (w, A)))
      ∂Replica.conditional (Split.law d (base u v J d)) γ σ A) ≤
    ∫⁻ w, ENNReal.ofReal (Real.exp (U (replica w none)))
      ∂Replica.conditional (Split.law d (base u v J d)) γ σ A := by
  have := (base_weight u v J d).prob hd
  have hp := conditional_density ((base_weight u v J d).hasDensity hd) γ hσ A
  obtain ⟨k, hk, he⟩ := stack_factor u v J hb hd (scale_pos γ hσ) (reading γ A)
  exact hT.lintegral_transform hb (fun p => hd.pos p.2) hp hk.le he
    (fun w => U (replica w none))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
