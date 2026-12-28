module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Interval

/-! The energy is a number attached to the normalized
kernel of a single magnetic law. Positivity and orthogonality
rule out any other leading exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
open Sphere.Power (Leading)
open NonGaussian.Pairing (WordBound)

variable {d : ℝ} {x : Magnetic K Δ}

def exponent (K : Kernel 2) (Δ : ℝ) : ℝ :=
  sInf {d | ∃ y, Profile K Δ d y}

variable {e : ℝ} {y : Magnetic K Δ} (h : Geometry K Δ)
    (hx : Profile K Δ d x)
include h hx

theorem Profile.le (hy : Profile K Δ e y) : d ≤ e := by
  by_contra! he
  have hz := hx.cutoff h (by norm_num : (0:ℝ)<1/2) (by norm_num) he
  have hh := hz y (Leading.eigen hy).band
  rw [shot_axis (by norm_num : (0:ℝ)<1/2) (by norm_num),real_inner_comm] at hh
  exact (Leading.positive hy).ne' hh

theorem Profile.exponent : exponent K Δ = d := by
  have he : {e | ∃ y, Profile K Δ e y} = {d} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    rintro e ⟨y,hy⟩
    exact le_antisymm (hy.le h hx) (hx.le h hy)
  rw [Dipole.exponent,he,csInf_singleton]

theorem Profile.unique (hy : Profile K Δ e y) : d = e ∧ x = y := by
  have he := le_antisymm (hx.le h hy) (hy.le h hx)
  subst e
  exact ⟨rfl,tendsto_nhds_unique (Leading.limit hx) (Leading.limit hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
