module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Monotone
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Projecting the representing vector onto the closed real range
of the physical quarter map gives actual self-adjoint approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self line)
open Cap.Local (response)
open Refined.Blend (Affine Prepared)
open scoped Real InnerProductSpace ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {U : Motion H} {F : H → ℝ}
    {Y : H →L[ℂ] H} {C : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open Filter Set
open scoped Topology

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem in_range (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (X : self B.commutant) :
    Row.opposite u v X ∈ LinearMap.range (Row.quarter u v) := by
  have w : Cyclic B.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  have t : Cyclic B.commutant.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨Y,_,hy⟩ := Pass.change_side v w t X
  have he (A B : VonNeumannAlgebra H) (h : A = B) (i : Cyclic A Ω)
      (j : Cyclic A.commutant Ω) (k : Cyclic B Ω) (l : Cyclic B.commutant Ω) :
      LinearMap.range (Row.quarter i j) = LinearMap.range (Row.quarter k l) := by
    subst B
    rfl
  rw [he _ _ (VonNeumannAlgebra.commutant_commutant _).symm u v w t]
  exact ⟨Y,hy⟩

theorem project (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (z : H) :
    ∃ (w : H) (Y : ℕ → self B),
      Tendsto (fun n => Row.quarter u v (Y n)) atTop (𝓝 w) ∧
      ∀ X : self B.commutant, ⟪z,Row.opposite u v X⟫_ℝ = ⟪w,Row.opposite u v X⟫_ℝ := by
  let V := (LinearMap.range (Row.quarter u v)).topologicalClosure
  have hv : V.starProjection z ∈ closure (Set.range (Row.quarter u v)) := V.starProjection_apply_mem z
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have he (n : ℕ) : ∃ Y, Row.quarter u v Y = a n := ha n
  choose Y hY using he
  refine ⟨V.starProjection z,Y,?_,fun X => ?_⟩
  · simp only [hY]
    exact ht
  have hX : Row.opposite u v X ∈ V := Submodule.le_topologicalClosure _ (in_range u v X)
  exact sub_eq_zero.mp ((inner_sub_left ..).symm.trans
    (Submodule.inner_left_of_mem_orthogonal hX (V.sub_starProjection_mem_orthogonal z)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Image
end
