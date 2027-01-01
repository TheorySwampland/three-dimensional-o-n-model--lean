module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Factor
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A change of the test family preserving linear relations transports any finite record to an actual continuous field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Finset

variable [Fintype I]

def readings (f : I → SpinTest 2) : Field 2 →ₗ[ℝ] (I → ℝ) where
  toFun ω := values f ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_sum (l : (I → ℝ) →ₗ[ℝ] ℝ) (f : I → SpinTest 2) (ω : Field 2) :
    l (values f ω) = ω (∑ i, l (Pi.single i 1) • f i) := by
  have he : values f ω = ∑ i, ω (f i) • (Pi.single i (1:ℝ) : I → ℝ) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ j)]
    · simp only [values,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    intro i _ hn
    simp only [Pi.smul_apply,Pi.single_eq_of_ne hn.symm,smul_zero]
  rw [he,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem represent {f g : I → SpinTest 2}
    (h : ∀ c : I → ℝ, ∑ i, c i • f i = 0 → ∑ i, c i • g i = 0) (ω : Field 2) :
    ∃ η : Field 2, ∀ i, η (f i) = ω (g i) := by
  have hi : values g ω ∈ LinearMap.range (readings f) := by
    by_contra hn
    obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    have he : ∑ i, l (Pi.single i 1) • f i = 0 := by
      apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
      intro η
      rw [← read_sum]
      exact hk ⟨η,rfl⟩
    exact hl ((read_sum l g ω).trans (by rw [h _ he,map_zero]))
  obtain ⟨η,hη⟩ := hi
  exact ⟨η,fun i => congrFun hη i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
