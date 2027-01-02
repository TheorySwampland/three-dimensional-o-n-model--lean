module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Motion
public import UniqueCFT.Entropy.Pulse.NotchTransport

/-! The real variational score is unchanged by antiunitary time reflection. This includes relative entropy on every invariant algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y : H} {P Q R : VonNeumannAlgebra H} {M : Set ℂ → VonNeumannAlgebra H}
    {C : Conjugation H} {c : ℂ} {b i o u a : ℝ} {step : ℕ → ℝ}

open Corner.Linear (cost)
open FiniteChain (relative score)

omit [CompleteSpace H] in
theorem normalized (C : Conjugation H) (x : H) :
    direction (C.act x) = C.act (direction x) := by
  rw [direction,direction,C.act.norm_map,map_smulₛₗ,map_inv₀,Complex.conj_ofReal]

omit [CompleteSpace H] in
theorem expect_real (C : Conjugation H) (x : H) (A : H →L[ℂ] H) :
    (expect (C.act x) (C.push A)).re = (expect x A).re := by
  rw [expect_apply,expect_apply,C.push_apply,C.twice,C.inner_eq]
  exact inner_re_symm (𝕜 := ℂ) (A x) x

theorem cost_eq (C : Conjugation H) (P : VonNeumannAlgebra H) (x Ω : H) :
    Corner.Linear.cost (C.image P) (C.act x) (C.act Ω) = Corner.Linear.cost P x Ω := by
  unfold Corner.Linear.cost FiniteChain.relative
  apply congrArg UniqueCFT.Entropy.Kosaki.entropyIntegral
  funext t
  unfold FiniteChain.score iSup
  refine congrArg sSup ?_
  ext z
  have he (A : H →L[ℂ] H) :
      2 * (expect (C.act x) (C.push A)).re -
        (t * (expect (C.act x) (star (C.push A) * C.push A)).re +
          (expect (C.act Ω) (C.push A * star (C.push A))).re) =
      2 * (expect x A).re - (t * (expect x (star A * A)).re + (expect Ω (A * star A)).re) := by
    rw [← C.push_star,← C.push_mul,← C.push_mul,expect_real,expect_real,expect_real]
  constructor
  · rintro ⟨⟨A,hA⟩,rfl⟩
    refine ⟨⟨C.push A,C.mem_image.mp hA⟩,?_⟩
    simpa only [C.push_twice] using (he (C.push A)).symm
  rintro ⟨A,rfl⟩
  exact ⟨⟨C.push A.val,C.push_mem_image A.property⟩,he A.val⟩

theorem reading (hf : C.act Ω = Ω) (hp : C.image P = P) (x : H) :
    Corner.Mix.reading P (C.act x) Ω = Corner.Mix.reading P x Ω := by
  have h := cost_eq C P (direction x) Ω
  rw [hp,hf] at h
  rw [Corner.Mix.reading,Corner.Mix.reading,C.act.norm_map,normalized,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
