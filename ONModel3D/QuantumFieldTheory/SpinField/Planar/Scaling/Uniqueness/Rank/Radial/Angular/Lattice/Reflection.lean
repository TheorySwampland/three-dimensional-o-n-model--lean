module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Polar

/-! Polarization of one independent angle copy. Spherical reflection
changes the sign of every leg in the outer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

theorem joined_injective (a b : Sheet) :
    Function.Injective (Fin.append a.outer b.z) := by
  refine Fin.append_injective_iff.mpr ⟨inv_injective.comp a.good.1,b.good.1,?_⟩
  intro i j he
  have h₁ : 1 < radius (a.outer i) := by
    rw [Sheet.outer,Function.comp_apply,inv_radius (a.good.2.1 i)]
    exact (one_lt_inv₀ (radius_pos (a.good.2.1 i))).mpr (a.good.2.2 i)
  rw [he] at h₁
  exact h₁.not_ge (b.good.2.2 j).le

namespace Mesh

variable (r : Mesh ν K Δ α)

def pair (k : ℕ) (a b : Sheet) :=
  mean ν ((r.outside k).read a * (r.inside k).read b)

theorem mean_mode (k : ℕ) (q : Fin n → Bool) (z : Config 2 n) :
    mean ν ((r.inside k).mode q z) = r.word k q z := by
  rw [Probe.mode,← scalar_apply,map_smul,scalar_apply,mean_test]
  rfl

theorem pair_eq (k : ℕ) (a b : Sheet) :
    r.pair k a b = (r.word k (Fin.append a.conjugate.q b.q) (Fin.append a.outer b.z) +
      r.word k (Fin.append a.conjugate.q b.conjugate.q) (Fin.append a.outer b.z)) / 2 := by
  change mean ν ((r.inside k).mode a.q a.outer * (r.inside k).mode b.q b.z) = _
  rw [← (r.inside k).signed a.q a.outer, Probe.times,← scalar_apply,map_smul,map_add,
    scalar_apply,scalar_apply,mean_mode,mean_mode,smul_eq_mul]
  rw [one_div,inv_mul_eq_div]
  rfl

theorem pair_nonneg (k : ℕ) (a b : Sheet) : 0 ≤ r.pair k a b := by
  rw [r.pair_eq]
  exact div_nonneg (add_nonneg (r.word_nonneg ..) (r.word_nonneg ..)) zero_le_two

theorem pair_limit (g : Geometry K Δ) (a b : Sheet) :
    Tendsto (fun k => r.pair k a b) atTop (𝓝 ⟪a.value K Δ,b.value K Δ⟫_ℝ) := by
  rw [real_right g]
  simp_rw [r.pair_eq]
  have h := r.limit _ (joined_injective a b)
  exact ((h (Fin.append a.conjugate.q b.q)).add
    (h (Fin.append a.conjugate.q b.conjugate.q))).div_const 2

end Mesh

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
