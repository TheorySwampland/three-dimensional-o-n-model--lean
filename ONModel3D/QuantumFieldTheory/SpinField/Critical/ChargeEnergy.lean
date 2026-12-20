module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTaylor

/-! Ferromagnetic edge expansion with two circular labels and all
remaining real coordinates. The torus may have loops or parallel edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {h : i ≠ j} {T : Type} [Fintype T]

theorem circular_edge (i j : Fin N) (s t : Spin N) :
    ((1/2:ℝ):ℂ) * (coord i j s * conj (coord i j t) +
      conj (coord i j s) * coord i j t) =
      (↑(s.val i * t.val i + s.val j * t.val j) : ℂ) := by
  apply Complex.ext <;> simp [coord,Complex.mul_re,Complex.mul_im] <;> ring

theorem Series.edge (h : i ≠ j) (x y : T) :
    Series h (fun η => (↑⟪(η x).val,(η y).val⟫_ℝ : ℂ)) := by
  let R := (Finset.univ.erase i).erase j
  have hx := Term.positive h x
  have hy := Term.positive h y
  have hp := (((hx.mul hy.conjugate).series.add (hx.conjugate.mul hy).series).scale
    (by norm_num : (0:ℝ) ≤ 1/2))
  have hq : Series h (fun η : T → Spin N =>
      ∑ k ∈ R, (↑((η x).val k) : ℂ) * ↑((η y).val k)) := by
    refine Series.sum R (fun k η => (↑((η x).val k) : ℂ) * ↑((η y).val k)) ?_
    intro k hk
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    exact ((Term.other h x hki hkj).mul (Term.other h y hki hkj)).series
  refine (hp.add hq).congr fun η => ?_
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [circular_edge,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i),← Finset.sum_erase_add _ _ hj]
  simp only [R,star_trivial,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
  ring

variable [AddCommGroup T] {β : ℝ} {π : Site →+ T}

theorem Series.energy (h : i ≠ j) (π : Site →+ T) :
    Series h (fun η => (torusEnergy π η : ℂ)) := by
  simp only [torusEnergy,Complex.ofReal_sum]
  refine Series.sum Finset.univ (fun x η =>
    ∑ k : Fin 3, (↑⟪(η x).val,(η (x+π (Pi.single k 1))).val⟫_ℝ : ℂ)) ?_
  intro x _
  exact Series.sum Finset.univ (fun k η =>
    (↑⟪(η x).val,(η (x+π (Pi.single k 1))).val⟫_ℝ : ℂ))
      (fun _ _ => Series.edge h _ _)

def density (N : ℕ+) (β : ℝ) (π : Site →+ T) (η : T → Spin N) : ℂ :=
  ↑(torusWeight β π η / torusPartition N β π)

theorem weight_density (h : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T) :
    Weight h (density N β π) := by
  have hp := ((Series.energy h π).scale hb).exp.scale
    (inv_nonneg.mpr (torusPartition_pos N β π).le)
  have hq : Series h (density N β π) := by
    refine hp.congr fun η => ?_
    rw [density,torusWeight,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  simpa only [mul_one] using hq.act (Weight.one h)

theorem integral_torus_complex (β : ℝ) (π : Site →+ T) (P : (T → Spin N) → ℂ) :
    (∫ η, P η ∂(torusLaw N β π).toMeasure) =
      ∫ η, P η * density N β π η ∂spinProduct N T := by
  have hm := ((continuous_torusWeight N β π).div_const (torusPartition N β π)).measurable.ennreal_ofReal
  change (∫ η, P η ∂(spinProduct N T).withDensity
    (fun η => ENNReal.ofReal (torusWeight β π η / torusPartition N β π))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  have hw : 0 ≤ torusWeight β π η := (Real.exp_pos _).le
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg hw (torusPartition_pos N β π).le),
    Complex.real_smul,density,mul_comm]

theorem Series.torus_nonneg {P : (T → Spin N) → ℂ} (hp : Series h P)
    (hb : 0 ≤ β) (π : Site →+ T) : 0 ≤ ∫ η, P η ∂(torusLaw N β π).toMeasure := by
  rw [integral_torus_complex]
  exact (hp.act (weight_density h hb π)).integral_nonneg

theorem torus_prod_le_exp {I : Type} [Fintype I] (hb : 0 ≤ β) (π : Site →+ T)
    (f : I → (T → Spin N) → ℂ) (hf : ∀ x, Series h (f x)) :
    (∫ η, ∏ x, f x η ∂(torusLaw N β π).toMeasure) ≤
      ∫ η, Complex.exp (∑ x, f x η) ∂(torusLaw N β π).toMeasure := by
  rw [integral_torus_complex,integral_torus_complex]
  exact Series.prod_le_exp_sum f hf (weight_density h hb π)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
