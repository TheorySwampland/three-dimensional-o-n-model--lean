module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Signed

/-! Insert the reduced series into the comparison of consecutive marks at one site. All four spin means become finite combinations of alternating series of independent chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open LeeYang.Tilt (value)
open StatisticalMechanics.LayerBridge.Capacity (mean_const_mul)
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E}
  {a ψ b d : I → ℝ} {k : Kernel I} {c : ℝ≥0∞} {F : Reading I}

/-- The source windows: positive legs in a, negative legs in b, and the compared window d. -/
def windows (a b d : I → ℝ) : Fin 3 → I → ℝ := ![a,b,d]

omit [DecidableEq I] in
theorem source_base (a b d : I → ℝ) (h p : ℝ) (z : I → Circle) :
    LeeYang.Tilt.source (windows a b d) 1 ![h,0,0] ![0,p,0] z =
      h*planar a 1 z + p*conj (planar b 1 z) := by
  simp [LeeYang.Tilt.source,windows,Fin.sum_univ_three]

omit [DecidableEq I] in
theorem source_side (a b d : I → ℝ) (z : I → Circle) :
    LeeYang.Tilt.source (windows a b d) 1 ![0,0,1] 0 z = planar d 1 z := by
  simp [LeeYang.Tilt.source,windows,Fin.sum_univ_three]

variable (g) (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b)

omit [DecidableEq I] in
theorem continuous_planar (a : I → ℝ) : Continuous fun σ : I → Spin 2 => planar a 1 (XY.points I σ) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul
    (continuous_subtypeVal.comp ((continuous_apply i).comp (XY.points I).continuous)))

omit [DecidableEq I] in
theorem continuous_charge (ψ : I → ℝ) : Continuous fun σ : I → Spin 2 => charge ψ (XY.points I σ) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_const.mul
    (continuous_subtypeVal.comp ((continuous_apply i).comp (XY.points I).continuous))).pow 2)

theorem term_minus (P N : I → ℕ) (z : I → Circle) (i : I) :
    Clone.term 1 P (N + Pi.single i 1) z = conj (Clone.amplitude 1 z i) * Clone.term 1 P N z :=
  Clone.term_right ..

theorem term_plus (P N : I → ℕ) (z : I → Circle) (i : I) :
    Clone.term 1 (P + Pi.single i 1) N z = Clone.amplitude 1 z i * Clone.term 1 P N z :=
  Clone.term_left ..

/-- The k negative legs at x. -/
def legsAt (x : I) : ℕ → I → ℕ
  | 0 => 0
  | k+1 => legsAt x k + Pi.single x 1

theorem term_legs (P : I → ℕ) (z : I → Circle) (x : I) (k : ℕ) :
    Clone.term 1 P (legsAt x k) z = conj (Clone.amplitude 1 z x) ^ k * Clone.term 1 P 0 z := by
  induction k with
  | zero => rw [legsAt,pow_zero,one_mul]
  | succ k ih => rw [legsAt,term_minus,ih,pow_succ]; ring

include ha hψ hb

theorem value_sum (h p : ℝ) (x : I) (k : ℕ) :
    value g 1 ψ x (windows a b d) ![h,0,0] ![0,p,0] k =
      ((-Complex.I)^k * sum g a ψ b h p idle 0 (legsAt x k)).re := by
  have hs : sum g a ψ b h p idle 0 (legsAt x k) =
      total h p fun t => nu g (word g a ψ b t.1 t.2.1 t.2.2 0 (legsAt x k)) :=
    congrArg (total h p) (funext fun t => by rw [behind,act_idle])
  rw [hs,← mean_series g ha hψ hb h p 0 (legsAt x k)]
  refine congrArg (StatisticalMechanics.LeeYang.mean _) (funext fun σ => congrArg Complex.re ?_)
  simp only [source_base,term_legs,Clone.term_zero,mul_pow,mul_one,charge]
  ring

theorem slope_sum (h p : ℝ) (x : I) (k : ℕ) :
    LeeYang.Tilt.slope g 1 ψ x (windows a b d) ![h,0,0] ![0,p,0] ![0,0,1] 0 k =
      ((-Complex.I)^(k+1) * total h p fun t =>
        ∑ i, d i * nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) (legsAt x k))).re := by
  have hH := (LY.admits g (1 : I → ℝ)).1
  have hs (i : I) := mean_series g ha hψ hb h p (Pi.single i 1) (legsAt x k) ((-Complex.I)^(k+1))
  have ht : (total h p fun t => ∑ i, d i *
      nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) (legsAt x k))) =
      ∑ i, (d i:ℂ) * total h p fun t =>
        nu g (word g a ψ b t.1 t.2.1 t.2.2 (Pi.single i 1) (legsAt x k)) := by
    simp only [total,← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => (word_fine g ha hψ hb h p _ _).mul_left (d i:ℂ)]
    refine tsum_congr fun t => ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  rw [ht,Finset.mul_sum,Complex.re_sum]
  simp only [mul_left_comm _ (_:ℂ) (total _ _ _),Complex.re_ofReal_mul,← hs]
  rw [LeeYang.Tilt.slope]
  rw [show (fun σ : I → Spin 2 => _) = fun σ => ∑ i ∈ Finset.univ, d i *
      ((-Complex.I)^(k+1) * (Complex.exp (-Complex.I*(h*planar a 1 (XY.points I σ)+
        p*conj (planar b 1 (XY.points I σ)))) * Complex.exp (charge ψ (XY.points I σ)) *
          Clone.term 1 (Pi.single i 1) (legsAt x k) (XY.points I σ))).re from ?_]
  · refine linear_sum _ hH Finset.univ d fun i => ?_
    refine Complex.continuous_re.comp (continuous_const.mul (((Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (continuous_planar a)).add
        (continuous_const.mul (Complex.continuous_conj.comp (continuous_planar b)))))).mul
      (Complex.continuous_exp.comp (continuous_charge ψ))).mul
        ((Clone.term 1 _ _).continuous.comp (XY.points I).continuous)))
  · funext σ
    simp only [← Complex.re_ofReal_mul,← Complex.re_sum]
    refine congrArg Complex.re ?_
    have hz (i : I) : Clone.term 1 (Pi.single i 1) (legsAt x k) (XY.points I σ) =
        Clone.amplitude 1 (XY.points I σ) i * conj (Clone.amplitude 1 (XY.points I σ) x) ^ k := by
      have := term_plus (0 : I → ℕ) (legsAt x k) (XY.points I σ) i
      rw [zero_add] at this
      rw [this,term_legs,Clone.term_zero,mul_one]
    simp only [source_base,source_side,hz,charge]
    rw [planar.eq_1 d,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
