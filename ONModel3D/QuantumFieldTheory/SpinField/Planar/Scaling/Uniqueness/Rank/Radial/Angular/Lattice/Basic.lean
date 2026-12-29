module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Basic.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Basic.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig

/-! # The vacuum wedge as a difference of two fixed packets -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical.Interaction Stress
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Dose.Neutral.Dipole (vacuum emptyWord)
open Thermal.Dose.Neutral.Fourier (cosine)
open Stress.Geometry Stress.Insertion.Radial Stress.Insertion.Radial.Buffer

private def emptySheet : Sheet :=
  ⟨0, Fin.elim0, emptyWord.point, emptyWord.good⟩

private theorem empty_index : (Finset.univ : Finset (Fin 0)) = ∅ := by decide

private theorem empty_value (K : Kernel 2) (Δ : ℝ) :
    emptySheet.value K Δ = vacuum K Δ := by
  rw [Sheet.value_eq, vacuum, vector_eq_state]
  have hm : emptySheet.mass Δ = 1 := by
    change (∏ i : Fin 0, mass Δ (emptyWord.point i)) = 1
    rw [empty_index, Finset.prod_empty]
  rw [hm, one_smul]
  change cosine K Δ (Fin.elim0 : Config 2 0) (Fin.elim0 : Fin 0 → Bool) =
    state (magneticExtension K) Δ (Fin.elim0 : Spin.Color 0) (Fin.elim0 : Config 2 0)
  unfold cosine
  rw [Finset.sum_eq_single (Fin.elim0 : Spin.Color 0)]
  · simp [Thermal.Dose.Neutral.Fourier.product]
  · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem empty_read (ξ : Probe) : ξ.read emptySheet = 1 := by
  change ξ.multiplier (Fin.elim0 : Config 2 0) • test
    (Thermal.Infrared.Replica.Matching.charge (Fin.elim0 : Fin 0 → Bool) (ξ.site ∘ Fin.elim0)) = 1
  rw [Probe.multiplier, empty_index, Finset.prod_empty, one_smul,
    Thermal.Infrared.Replica.Matching.charge, empty_index, Finset.prod_empty]
  ext x
  rw [test_apply]
  rfl

theorem basic_mem (K : Kernel 2) (Δ α : ℝ) (a : Sheet) :
    (Initial.basic K Δ a, base Δ a) ∈ Image K Δ α := by
  have h := (Image K Δ α).sub_mem (fixed_mem K Δ α emptySheet a)
    (fixed_mem K Δ α a emptySheet)
  simp only [empty_value, empty_read] at h
  have he : Double.wedge (vacuum K Δ) ((a.mass Δ) • cosine K Δ a.z a.q) =
      a.mass Δ • Initial.basic K Δ a := by
    simp only [Initial.basic, Double.wedge, Double.simple, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul, smul_sub]
    module
  rw [Sheet.value_eq] at h
  let c := (Real.sqrt 2)⁻¹ * (a.mass Δ)⁻¹
  have h' := (Image K Δ α).smul_mem c h
  convert h' using 1
  symm
  apply Prod.ext
  · dsimp only [c, Prod.smul_fst, Prod.fst_sub]
    rw [mul_comm, mul_smul]
    exact (congrArg ((a.mass Δ)⁻¹ • ·) he).trans
      (inv_smul_smul₀ (sheet_mass_pos Δ a).ne' _)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
