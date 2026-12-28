module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Interior

/-! Two marks on a charted graph give a reading with two double
insertions and two ordinary legs. This is one of the source tests
with three labels. The radii away from the four points can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram XY
open Bridge.Arm (labels labels_cons labels_nil)
open Bridge.Sector (residual)
open Bridge.Occupation (double)
open Long.Cone.Local (through seen_paths double_eq pathLabel wordAt)
open Relative.Weak (source State)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {I E : Type} [Fintype I] [Fintype E]

theorem word_source (a x y b : Site) :
    Harmonic.product pathLabel ![a,x,y,b] = source [a,y] [x] a b := by
  rw [Harmonic.product,Fin.prod_univ_four]
  change evaluation a * (evaluation x ^ 2)⁻¹ * evaluation y ^ 2 * (evaluation b)⁻¹ = _
  rw [Relative.Weak.source]
  simp only [labels_cons,labels_nil,mul_one,sq]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_inv]
  abel

theorem word_shift (hν : IsFreeBoundaryState betaChi ν) (o a x y b : Site) :
    Dipole.corr ν (source [a,y] [x] a b) = wordAt ν (a-o) (x-o) (y-o) (b-o) := by
  rw [← word_source,wordAt,← Lattice.value_shift hν pathLabel ![a-o,x-o,y-o,b-o] o]
  change Harmonic.value ν pathLabel ![a,x,y,b] = _
  congr 1
  funext i
  fin_cases i
  exacts [(add_sub_cancel o a).symm,(add_sub_cancel o x).symm,
    (add_sub_cancel o y).symm,(add_sub_cancel o b).symm]

variable [DecidableEq I] (g : Bridge.Graph I E) {q : I → ℝ}

theorem residual_source (hq : q ≤ 1) (P : Site → I) (a x y b : Site) :
    residual g q (Pi.single (P a) 1+double (P y)) (Pi.single (P b) 1+double (P x)) ≤
      (State.ofGraph g q P).read (source [a,y] [x] a b) := by
  have hr (m : I → ℕ) : XY.Current.ratePower (Real.sqrt ∘ q) m ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (Real.sqrt_nonneg _) _)
      fun i _ => pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hq i))
  rw [Sector.residual_eq]
  refine (mul_le_of_le_one_left (XY.fourier_nonneg _ (g.weaken_nonneg q) _)
    ((mul_le_of_le_one_left (XY.Current.ratePower_nonneg (fun i => Real.sqrt_nonneg (q i)) _)
      (hr _)).trans (hr _))).trans_eq ?_
  rw [Relative.Weak.source]
  simp only [State.ofGraph,labels_cons,labels_nil,mul_one,map_div,map_mul,
    Bridge.Arm.relabel_evaluation,double_eq,XY.Current.monomial_mul,XY.Current.monomial_single,
    pow_one,sq]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem through_source (hq : 0 ≤ q) (hu : q ≤ 1) (P : Site → I) (a x y b : Site) :
    4*through g q (P a) (P x) (P y) (P b) ≤
      ENNReal.ofReal ((State.ofGraph g q P).read (source [a,y] [x] a b)) := by
  rw [through,← mul_div_assoc,ENNReal.div_le_iff (Z_pos g q).ne' (Z_top g q),
    mul_comm (ENNReal.ofReal _)]
  refine (le_self_add.trans (seen_paths g hq (P a) (P x) (P y) (P b)).ge).trans ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (residual_source g hu P a x y b)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
