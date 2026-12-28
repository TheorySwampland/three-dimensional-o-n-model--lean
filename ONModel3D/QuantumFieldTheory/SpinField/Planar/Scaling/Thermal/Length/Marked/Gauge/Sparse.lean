module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Sparse

/-! Keep the mark while thinning the actual temperature rows to
distinct dyadic mesh indices. The history estimate belongs to the
same rows as the convergent magnetic moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open FirstZero.Return (Tail)
open Return (Schedule Family Sparse)
open scoped Topology

variable {D α B : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}
    {E : Set ℕ} {V U : Tail} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

theorem sparse (hF : Family s F) (hh : History s E α B) (hu : E ∈ V.val) :
    ∃ (b : ℕ → Band) (u : ℕ → ℕ) (U : Tail), Sparse b u (F V) U ∧
      ∀ᶠ i in atTop, Charge.Regular (X (b (u i))) (1+α) B (2^(u i)) := by
  obtain ⟨a,ha,hE,hl⟩ := hF.realize hu
  obtain ⟨k,hk,hi⟩ := strictMono_subseq_of_tendsto_atTop (s.grows.comp ha)
  let v := a ∘ k
  let u := s.u ∘ v
  let b := s.b ∘ v ∘ Function.invFun u
  have hv : Tendsto v atTop atTop := ha.comp hk.tendsto_atTop
  have he (i : ℕ) : b (u i) = s.b (v i) :=
    congrArg (s.b ∘ v) (Function.leftInverse_invFun (show Function.Injective u from hi.injective) i)
  let U : Tail := ⟨Ultrafilter.of (map u atTop), (Ultrafilter.of_le _).trans hi.tendsto_atTop⟩
  refine ⟨b,u,U,⟨hi,Ultrafilter.of_le _,?_,?_⟩,?_⟩
  · simp only [he]
    exact s.vanishing.comp hv
  · simp only [he]
    exact ⟨hl.1.comp hk.tendsto_atTop,fun n f =>
      ⟨(hl.2 n f).1,fun i => (hl.2 n f).2.1 (k i),(hl.2 n f).2.2.comp hk.tendsto_atTop⟩⟩
  filter_upwards [hv.eventually hh,hk.tendsto_atTop.eventually hE] with i h₁ h₂
  rw [he]
  exact h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
