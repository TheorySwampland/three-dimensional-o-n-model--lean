module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! The measured covariance in the box normalization is exactly
the lattice average of the corresponding susceptibility rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical NonGaussian Threshold Scaling
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : ℝ} {f g : RealTest}
    {n : ℕ} {x : Site} {S : LatticeFamily}

def normalization (hν : IsFreeBoundaryState betaChi ν) :=
  varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg

def weight (n : ℕ) (f : RealTest) (x : Site) := ((n:ℝ)⁻¹)^3 * f (sample n x)

theorem beyond (hn : 0 < n) (hx : x ∉ box n) : 1 < ‖sample n x‖ := by
  rw [norm_sample hn,lt_inv_mul_iff₀ (Nat.cast_pos.mpr hn),mul_one]
  exact lt_of_not_ge (fun h => hx (mem_box_norm.mpr h))

theorem Windows.mass (h : Windows t f g) (hn : 0 < n) :
    gridMass (reciprocal n hn) f = ∑ x ∈ box n, weight n f x := by
  refine (gridMass_hasSum (reciprocal n hn) f).unique
    (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  have he : f (sample n x) = 0 := by
    by_contra h'
    linarith only [beyond hn hx,h.support _ h',h.small]
  change ((n:ℝ)⁻¹)^3 * f (sample n x) = 0
  rw [he,mul_zero]

private theorem truncate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : 0 < n) (hf : ∀ x, 1 < ‖x‖ → f x = 0) (σ : Ω) :
    (((normalization hν (reciprocal n hn)).val • S (reciprocal n hn) σ) (componentTest 0 f)) =
      cutoff ν (reciprocal n hn) 0 f (box n) σ := by
  refine tendsto_nhds_unique (tendsto_cutoff (lattice_scaled hS (normalization hν))
    (reciprocal n hn) 0 f σ) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (box n)] with s hs
  rw [cutoff_eq_sum,cutoff_eq_sum]
  exact Finset.sum_subset hs fun x _ hx => by
    change amplitude ν _ * f (sample n x) * _ = 0
    rw [hf _ (beyond hn hx),mul_zero,zero_mul]

private theorem square (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) :
    (amplitude ν (meshRadius (reciprocal n hn)))^2 = ((n:ℝ)⁻¹)^3 / boxSum ν n := by
  have h := amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg hn
  rw [show meshRadius (reciprocal n hn) = n from meshRadius_reciprocal n hn,boxSum_eq,inv_pow,eq_div_iff (susceptibility_pos
    (Mesh.input_of_free hν).positive.twoPoint_nonneg _).ne']
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  linarith only [h]

theorem Windows.pair (h : Windows t f g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hn : 0 < n) :
    2 * windowPair (law ν S (normalization hν) (reciprocal n hn)) 0 f g =
      ∑ x ∈ box n, weight n f x * (row ν n g x / boxSum ν n) := by
  let a := reciprocal n hn
  have hh := Mesh.input_of_free hν
  have hf (x) (hx : 1 < ‖x‖) : f x = 0 := by
    by_contra he
    linarith only [hx,h.support x he,h.small]
  have hg (x) (hx : 1 < ‖x‖) : g x = 0 :=
    by_contra fun he => hx.not_ge (h.cutoff x he)
  have he : windowPair (law ν S (normalization hν) a) 0 f g =
      ∫ σ, Critical.cutoff ν a 0 f (box n) σ * Critical.cutoff ν a 0 g (box n) σ ∂ν.toMeasure := by
    have hu := (lattice_scaled hS (normalization hν)).mixedMoment_map ν a
      ![componentTest 0 f,componentTest 0 g]
    simpa only [a,law,windowPair,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,truncate hν hS hn hf,truncate hν hS hn hg] using hu
  rw [he,hh.symmetric.integral_cutoff_pair hh.reflected.stationary]
  norm_num only [PNat.val_ofNat,Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [row,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sampleCoeff,sampleCoeff,mul_mul_mul_comm,← sq,square hν hn]
  unfold weight sample
  rw [twoPoint_eq,show a.val = (n:ℝ)⁻¹ from rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
