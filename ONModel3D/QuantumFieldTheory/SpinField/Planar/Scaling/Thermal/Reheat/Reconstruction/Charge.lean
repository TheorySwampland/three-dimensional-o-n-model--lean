module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

/-! Inverting the real-component expansion of a magnetic word.
Only neutral signs contribute. Both signs retain their labelled
multiplicities if some sites of the lattice tuple coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Collision Filter MeasureTheory NonGaussian
open NonGaussian.Bridge.Arm (labels readCharge)
open StatisticalMechanics.PhaseDiagram
open Heat.Sign (coefficient charge single)
open Length.Return (Active)
open scoped ComplexConjugate

variable {n : ℕ} {ν : State}

def Balanced (s : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => s i = true).card =
    (Finset.univ.filter fun i => ¬s i = true).card

private def pos (s : Fin n → Bool) (x : Fin n → Site) :=
  (Finset.univ.filter fun i => s i = true).toList.map x

private def neg (s : Fin n → Bool) (x : Fin n → Site) :=
  (Finset.univ.filter fun i => ¬s i = true).toList.map x

private theorem charge_eq (s : Fin n → Bool) (x : Fin n → Site) :
    charge s x = labels (pos s x) / labels (neg s x) := by
  simp only [charge,single,Finset.prod_ite,pos,neg,labels,List.map_map,
    Finset.prod_map_toList,Function.comp_def,div_eq_mul_inv,Finset.prod_inv_distrib]

theorem unbalanced (hν : Active ν) {s : Fin n → Bool} (hs : ¬ Balanced s)
    (x : Fin n → Site) : readCharge ν (charge s x) = 0 := by
  rw [charge_eq, ← siteMoment_re, hν.siteMoment_unbalanced, Complex.zero_re]
  simpa only [Balanced,pos,neg,List.length_map,Finset.length_toList] using hs

private def atom (b : Bool) (u : Spin 2) : ℂ :=
  if b then (XY.point u : ℂ) else conj (XY.point u : ℂ)

private theorem component (u : Spin 2) (i : Fin 2) :
    2 * (u.val i : ℂ) = ∑ b : Bool, conj (Heat.Sign.phase b i) * atom b u := by
  have he : (XY.point u : ℂ) = (u.val 0 : ℂ) + u.val 1 * Complex.I := rfl
  rw [Fintype.sum_bool]
  fin_cases i <;> apply Complex.ext <;> simp [Heat.Sign.phase,atom,he] <;> ring_nf <;> rfl

private theorem expression (s : Fin n → Bool) (x : Fin n → Site) :
    (∫ σ, ∏ i, atom (s i) (σ (x i)) ∂ν.toMeasure) = siteMoment ν (pos s x) (neg s x) := by
  apply integral_congr_ae
  filter_upwards with σ
  simp only [atom, Finset.prod_ite, pos, neg, List.map_map, Finset.prod_map_toList,
    Function.comp_def, map_prod]

private theorem integral (hν : Active ν) (s : Fin n → Bool) (l : Fin n → Fin 2)
    (x : Fin n → Site) :
    (∫ σ, (∏ i, conj (Heat.Sign.phase (s i) (l i))) * ∏ i, atom (s i) (σ (x i)) ∂ν.toMeasure).re =
      coefficient s l * readCharge ν (charge s x) := by
  rw [integral_const_mul,expression,hν.siteMoment_real, Complex.re_mul_ofReal,
    charge_eq,siteMoment_re, ← map_prod]
  rfl

theorem expansion (hν : Active ν) (l : Fin n → Fin 2) (x : Fin n → Site) :
    (2:ℝ)^n * spinMoment ν l x =
      ∑ s : Fin n → Bool, coefficient s l * readCharge ν (charge s x) := by
  let F (s : Fin n → Bool) (σ : SpinConfiguration 2) :=
    (∏ i, conj (Heat.Sign.phase (s i) (l i))) * ∏ i, atom (s i) (σ (x i))
  have hi (s) : Integrable (F s) ν.toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    unfold atom
    split
    · exact continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply _))
    · exact Complex.continuous_conj.comp
        (continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply _)))
  have he (σ : SpinConfiguration 2) :
      ((2 ^ n * ∏ i, (σ (x i)).val (l i) : ℝ) : ℂ) = ∑ s, F s σ := by
    have htwo : ∏ _i : Fin n, (2 : ℂ) = 2 ^ n := by simp
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
      Complex.ofReal_prod,← htwo,← Finset.prod_mul_distrib]
    simp only [component, Fintype.prod_sum, Finset.prod_mul_distrib]
    rfl
  have hu := congrArg (fun f : SpinConfiguration 2 → ℂ => (∫ σ, f σ ∂ν.toMeasure).re)
    (funext he)
  simp only [integral_complex_ofReal,integral_const_mul, Complex.ofReal_re,
    integral_finsetSum _ (fun i _ => hi i), Complex.re_sum] at hu
  exact hu.trans (Finset.sum_congr rfl fun s _ => integral hν s l x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
end
