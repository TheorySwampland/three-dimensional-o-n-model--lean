module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment

/-! The magnetic covariance of the prescribed vector field, written in common position and displacement coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

def mesh (i : ℕ) : Spacing := ⟨unit i,unit_pos i⟩

theorem vanishing (hv : Tendsto v atTop atTop) : Critical.Vanishing (mesh ∘ v) :=
  unit_zero hv

theorem fine (i : ℕ) : (mesh i).val ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem radius (i : ℕ) : Critical.meshRadius (mesh i) = 2^i := by
  rw [Critical.meshRadius,mesh]
  simp only [unit,inv_inv]
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow,Nat.floor_natCast,max_eq_right]
  exact one_le_pow₀ (by decide)

theorem sample (i : ℕ) (x : Site) : point i x = samplePoint (Volume.scale i) x := by
  funext j
  exact point_apply i x j

def sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (f g : RealTest) :=
  ∑' z : Site, ∑' x : Site, f (point i x) * g (point i x + point i z) * twoPoint ν z

theorem pair (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (i : ℕ) (l : Fin 2) (f g : RealTest) :
    windowPair (ν.map (F (mesh i))) l f g =
      (Critical.amplitude ν (2^i))^2 / 2 * sum ν i f g := by
  have h := Mesh.input_of_free hν
  rw [Mesh.normalized_eq hF h.normalized (fine i)]
  let E := (Equiv.prodComm Site Site).trans Critical.pairDisplacement
  have hs := E.hasSum_iff.mpr
    (Mesh.hasSum_moment h.lattice (mesh i) (fun _ : Fin 2 => l) ![f,g])
  have hh : HasSum (fun p : Site × Site => (Critical.amplitude ν (2^i))^2 / 2 *
      (f (point i p.2) * g (point i p.2+point i p.1) * twoPoint ν p.1))
      (windowPair (ν.map (h.field (mesh i))) l f g) := by
    simp only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hs
    refine hs.congr_fun fun p => ?_
    simp only [E,Function.comp_apply,Equiv.trans_apply,Equiv.prodComm_apply,
      Critical.pairDisplacement,Equiv.coe_fn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
      Critical.sampleCoeff,radius,Critical.spinMoment,Fin.prod_univ_two]
    rw [← point_add,h.symmetric.coordinate_pair h.reflected.stationary l,add_sub_cancel_left]
    symm
    change Critical.amplitude ν (2^i) * f (point i p.2) *
      (Critical.amplitude ν (2^i) * g (point i (p.2+p.1))) *
      (twoPoint ν p.1 / ((2 : ℕ+).val:ℝ)) = _
    norm_num
    ring
  rw [← hh.tsum_eq,hh.summable.tsum_prod,sum,← tsum_mul_left]
  exact tsum_congr fun _ => tsum_mul_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
