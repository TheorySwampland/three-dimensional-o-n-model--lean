module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Wall

/-! The normalized field specification in the window and its exponential
test are finite graph means with the same exterior profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open ExternalField (Profile action fieldExpectation fieldResample moved pressure source unit windowTest)

variable {N : ℕ+}

theorem profile_mean (β : ℝ) (j : Fin N) (h : ℝ) (Λ : Finset Site)
    (τ : SpinConfiguration N) (F : Pattern N Λ → ℝ) :
    fieldExpectation β (unit j) h Λ (fun x => (τ x).val) F =
      LeeYang.mean (action β Λ (profile β j h Λ τ) 0) F := by
  have he (η : Pattern N Λ) : ExternalField.Upper.fieldEnergy (unit j) h Λ η =
      h * ∑ i, (η i).val j := by
    simp [ExternalField.Upper.fieldEnergy, unit, EuclideanSpace.inner_single_left]
  rw [ExternalField.Upper.fieldExpectation_quotient, LeeYang.mean, LeeYang.partition]
  simp only [he, profile_weight]

variable {S : Finset Site} {R : ℕ} {b : Profile N}

theorem read_mean (β : ℝ) (j : Fin N) (h : ℝ) (hS : S ⊆ box R) (hb : ∀ x ∉ S, b x = 0)
    (τ : SpinConfiguration N) :
    read β j h S b R τ =
      LeeYang.mean (action β (box R) (profile β j h (box R) τ) 0)
        (fun η => Real.exp (source (box R) b 0 η)) := by
  have hm : move 0 S ⊆ box R := by
    intro x hx
    apply hS
    rw [← zero_add x] at hx
    exact (mem_move 0 x).mp hx
  have h0 (y : Profile N) : moved 0 y = y := funext fun x => congrArg y (sub_zero x)
  have hs (σ : SpinConfiguration N) : shift 0 σ = σ := funext fun x => congrArg σ (zero_add x)
  rw [read, fieldResample, profile_mean]
  refine congrArg (LeeYang.mean _) (funext fun η => congrArg Real.exp ?_)
  simpa only [hs, h0] using ExternalField.Upper.windowSource_shift hb
    (l := (0 : Profile N)) (fun _ _ => rfl) hm τ η

theorem read_pressure (β : ℝ) (j : Fin N) (h : ℝ) (hS : S ⊆ box R) (hb : ∀ x ∉ S, b x = 0)
    (τ : SpinConfiguration N) :
    read β j h S b R τ =
      Real.exp (pressure β (box R) (profile β j h (box R) τ + b) 0 -
        pressure β (box R) (profile β j h (box R) τ) 0) := by
  rw [read_mean β j h hS hb, ExternalField.Upper.mean_exp_source]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
end
