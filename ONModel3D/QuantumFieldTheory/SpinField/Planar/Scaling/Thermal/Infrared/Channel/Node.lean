module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Criterion

/-! One interior radius works simultaneously for every node of a finite
test. Its change of unit gives a common positive factor at each energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}
open Reheat.Reconstruction.Spectral
open Crossing (Sector)
open Finsupp (linearCombination)

variable {g : Sector} {c : Node →₀ ℝ}

def phase (i : Node) := Complex.exp ((pointAt i).arg * Complex.I)

def ratio (t : ℝ) (i : Node) := ‖pointAt i‖ / (t^2)

theorem phase_unit (i : Node) : ‖phase i‖ = 1 := by simp [phase]

theorem phase_eq (i : Node) : (‖pointAt i‖:ℂ) * phase i = pointAt i :=
  Complex.norm_mul_exp_arg_mul_I _

theorem phase_arg (i : Node) : (phase i).arg = (pointAt i).arg := by
  have hh := Complex.arg_ofReal_mul (norm_pos_iff.mpr (node_interior i).1) (phase i)
  rw [phase_eq] at hh
  exact hh.symm

theorem ratio_phase (ht : 0 < t) (i : Node) :
    ((t^2 * ratio t i:ℝ):ℂ) * phase i = pointAt i := by
  rw [ratio,mul_div_cancel₀ _ (sq_pos_of_pos ht).ne',phase_eq]

theorem ratio_pos (ht : 0 < t) (i : Node) : 0 < ratio t i :=
  div_pos (norm_pos_iff.mpr (node_interior i).1) (sq_pos_of_pos ht)

theorem common (c : Node →₀ ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i ∈ c.support, ratio t i < 1 := by
  have h : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i ∈ c.support, ‖pointAt i‖ < t^2 := by
    refine (eventually_all_finset c.support).mpr fun i _ => ?_
    have hh : Tendsto (fun t : ℝ => t^2) (𝓝[<] 1) (𝓝 1) := by
      simpa only [one_pow] using!
        (((tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1)).pow 2)
    exact hh.eventually_const_lt (node_interior i).2
  have ho : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t ∧ t < 1 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨t,⟨ht,ht'⟩,hk⟩ := (ho.and h).exists
  exact ⟨t,ht,ht',fun i hi => (div_lt_one (sq_pos_of_pos ht)).mpr (hk i hi)⟩

theorem test {a : ℝ} (ha : g = .singlet → e ≤ a)
    (hc : 0 ≤ linearCombination ℝ (mode (g := g) (e := e)) c)
    (ht : 0 < t) (ht' : ∀ i ∈ c.support, ratio t i < 1) :
    Energy.Test c.support c (ratio t) phase a := by
  refine ⟨fun i _ => phase_unit i,fun i _ => ratio_pos ht i,ht',fun b hb l hl => ?_⟩
  let x : region g e := ⟨(b,l),fun _ => hl,fun he => (ha he).trans hb⟩
  have hm := hc x
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mode,Crossing.Spectrum.partialWave,x] at hm
  refine (mul_nonneg (Real.rpow_nonneg (sq_nonneg t) b |> inv_nonneg.mpr) hm).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ratio,phase_arg,Real.div_rpow (norm_nonneg _) (sq_nonneg _),div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
