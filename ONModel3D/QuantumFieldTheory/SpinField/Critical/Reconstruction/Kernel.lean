module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.WickEntry
import IsingI.Boundary

/-! The native Wick-pair contract and the spectrum kernel give one
witness with both properties. Boundary uniqueness identifies the kernels
on the tube. Linearity upgrades the literal Bochner equalities on the
Euclidean section to integrability, even on tests with zero reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction

variable {n : ℕ} {S : Test 2 n →L[ℂ] ℂ} {w : Test 2 n → ℂ}
  {F G : ComplexConfig 2 n → ℂ}

def TubeGrowth (F : ComplexConfig 2 n → ℂ) : Prop :=
  ∀ K : Set (Config 2 n), IsCompact K → K ⊆ {y | ForwardDirection y} →
    ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ x y : Config 2 n, y ∈ K →
      ‖F (approach x y 1)‖ ≤ C * (1 + ‖x‖) ^ p

theorem TubeGrowth.congr_boundary (hg : TubeGrowth G)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (hbF : HasBoundaryValue F w) (hbG : HasBoundaryValue G w) : TubeGrowth F := by
  intro K hc hd
  obtain ⟨C,p,hC,h⟩ := hg K hc hd
  refine ⟨C,p,hC,fun x y hy => ?_⟩
  rw [IsingI.eq_of_boundary_eq hF hG hbF hbG _ (IsingI.approach_mem_forwardTube (hd hy)
    zero_lt_one x)]
  exact h x y hy

theorem integrable_section_of_nonzero
    (he : ∀ f : ZeroTest 2 n, S f.val = ∫ x, F (wickRotate x) * f.val x)
    {g : ZeroTest 2 n} (hg : S g.val ≠ 0) (f : ZeroTest 2 n) :
    Integrable (fun x => F (wickRotate x) * f.val x) := by
  have hi (t : ZeroTest 2 n) (ht : S t.val ≠ 0) :
      Integrable (fun x => F (wickRotate x) * t.val x) := by
    by_contra h
    exact ht ((he t).trans (integral_undef h))
  by_cases hf : S f.val = 0
  · have hfg : S (f+g).val ≠ 0 := by
      change S (f.val + g.val) ≠ 0
      rwa [map_add,hf,zero_add]
    refine ((hi (f+g) hfg).sub (hi g hg)).congr (Eventually.of_forall fun x => ?_)
    change F (wickRotate x) * (f.val x + g.val x) - F (wickRotate x) * g.val x = _
    rw [mul_add,add_sub_cancel_right]
  · exact hi f hf

/-- A zero Euclidean entry is paired with the zero kernel, even when
the original representative was specified only through its integrals. -/
theorem WickEntry.common_kernel (hw : WickEntry (fun f : ZeroTest 2 n => S f.val) w)
    (hG : DifferentiableOn ℂ G (forwardTube 2 n)) (hg : TubeGrowth G)
    (hb : HasBoundaryValue G w) :
    ∃ K : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ K (forwardTube 2 n) ∧
      TubeGrowth K ∧ HasBoundaryValue K w ∧
      ∀ f : ZeroTest 2 n, Integrable (fun x => K (wickRotate x) * f.val x) ∧
        S f.val = ∫ x, K (wickRotate x) * f.val x := by
  by_cases hz : ∀ f : ZeroTest 2 n, S f.val = 0
  · rw [show (fun f : ZeroTest 2 n => S f.val) = 0 from funext hz] at hw
    rw [hw.unique (WickEntry.zero n)]
    refine ⟨fun _ => 0,differentiableOn_const _,?_,?_,?_⟩
    · intro A _ _
      exact ⟨1,0,one_pos,fun _ _ _ => by simp⟩
    · intro f η _
      simp only [zero_mul,integral_zero,Pi.zero_apply]
      exact tendsto_const_nhds
    · intro f
      simp only [hz,zero_mul,integral_zero,and_true]
      exact integrable_zero _ _ _
  · push Not at hz
    obtain ⟨g,hg'⟩ := hz
    obtain ⟨F,hF,hbF,he⟩ := hw
    exact ⟨F,hF,hg.congr_boundary hF hG hbF hb,hbF,
      fun f => ⟨integrable_section_of_nonzero he hg' f,he f⟩⟩

theorem joint_wick_of_entries {N : ℕ+} {M : MomentFamily N} {W : JointDistribution 2 (Fin N)}
    (hw : ∀ n l, WickEntry (fun f : ZeroTest 2 n => M n l f.val) (W n l))
    (ha : ∀ n l, ∃ G : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ G (forwardTube 2 n) ∧
      TubeGrowth G ∧ HasBoundaryValue G (W n l)) :
    IsJointWickPair M W := by
  intro n l
  obtain ⟨G,hG,hg,hb⟩ := ha n l
  exact (hw n l).common_kernel hG hg hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
