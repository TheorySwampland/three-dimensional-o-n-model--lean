module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowMass
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Fejer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import NonzeroQFT.Magnetization

/-! One discrete integration by parts in the lattice Fourier sum.
Translation by one site introduces a complex phase. Jordan's inequality
bounds the corresponding chord below throughout the frequency cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open QFTInfra.Foundation Critical Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint summable_norm_latticePoint)

private theorem chord_lower {t : ℝ} (ht : |t| ≤ π) :
    2 / π * |t| ≤ ‖1 - Complex.exp (↑t * Complex.I)‖ := by
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  rw [norm_sub_rev,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,htwo]
  have hs := Real.mul_abs_le_abs_sin (x := t / 2)
    (by rw [abs_div,htwo]; exact div_le_div_of_nonneg_right ht zero_le_two)
  rw [abs_div,htwo] at hs
  linarith

theorem planeWave_step (a : Spacing) (q : Point 2) (i : Fin 3) (z : Site) :
    planeWave q (latticePoint a.val (z + Pi.single i 1)) =
      Complex.exp (↑(a.val * q i) * Complex.I) * planeWave q (latticePoint a.val z) := by
  have hl (j : Fin 3) :
      q j * latticePoint a.val (z + Pi.single i 1) j =
        (if j = i then a.val * q i else 0) + q j * latticePoint a.val z j := by
    by_cases hj : j = i
    · subst j
      simp [latticePoint]
      ring
    · simp [latticePoint,hj]
  simp only [planeWave,hl,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Complex.ofReal_add,add_mul,Complex.exp_add]

private def waveTerm (a : Spacing) (f : RealTest) (q : Point 2) (z : Site) : ℂ :=
  a.val^3 • (planeWave q (latticePoint a.val z) * (f (latticePoint a.val z) : ℂ))

private theorem waveTerm_hasSum (a : Spacing) (f : RealTest) (q : Point 2) :
    HasSum (waveTerm a f q) (sampledTransform a f q) :=
  tendsto_finiteTransform a f q

theorem sampledTransform_le_sum (a : Spacing) (f : RealTest) (q : Point 2) :
    ‖sampledTransform a f q‖ ≤ a.val^3 * ∑' z : Site, |f (latticePoint a.val z)| := by
  have hs : Summable (fun z : Site => |f (latticePoint a.val z)|) := by
    simpa only [Real.norm_eq_abs] using summable_norm_latticePoint a.property f
  refine (waveTerm_hasSum a f q).norm_le_of_bounded (hs.hasSum.mul_left _) ?_
  intro z
  simpa only [Real.norm_eq_abs,waveTerm] using (norm_waveTerm a f z q).le

theorem sampledTransform_le_difference (a : Spacing) (f : RealTest) (q : Point 2)
    (i : Fin 3) (hq : a.val • q ∈ frequencyCell) :
    2 / π * |a.val * q i| * ‖sampledTransform a f q‖ ≤
      a.val^3 * ∑' z : Site, |f (latticePoint a.val (z + Pi.single i 1)) -
        f (latticePoint a.val z)| := by
  let e : Site ≃ Site := Equiv.addRight (Pi.single i 1)
  let w := Complex.exp (↑(a.val * q i) * Complex.I)
  have ht : |a.val * q i| ≤ π := abs_le.mpr (hq i (Set.mem_univ i))
  refine (mul_le_mul_of_nonneg_right (chord_lower ht) (norm_nonneg _)).trans ?_
  rw [← norm_mul,sub_mul,one_mul]
  have hs : Summable (fun z : Site => f (latticePoint a.val z)) :=
    (summable_norm_latticePoint a.property f).of_norm
  have hd : Summable (fun z : Site => |f (latticePoint a.val (z + Pi.single i 1)) -
      f (latticePoint a.val z)|) := by
    simpa only [Real.norm_eq_abs,e,Function.comp_apply,Equiv.coe_addRight] using
      ((e.summable_iff.mpr hs).sub hs).norm
  have h := waveTerm_hasSum a f q
  refine ((e.hasSum_iff.mpr h).sub (h.mul_left w)).norm_le_of_bounded
    (hd.hasSum.mul_left _) ?_
  intro z
  simp only [Function.comp_apply,e,Equiv.coe_addRight,waveTerm]
  rw [mul_smul_comm,← smul_sub,← mul_assoc,← planeWave_step,
    ← mul_sub,← Complex.ofReal_sub,norm_smul,Real.norm_of_nonneg (pow_nonneg a.property.le _),
    norm_mul,norm_planeWave,one_mul,Complex.norm_real,Real.norm_eq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
