module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Control
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Cumulant

/-! Write the box-unit observables directly in terms of the spin moments
of the input state. The spatial variation uses only a derivative of the
sampled test. The cell volume contributes a separate common term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice

open Critical NonGaussian MeasureTheory
open Speed (spacing)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {n : ℕ}

def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (x : Fin n → Site) : ℝ :=
  (∏ j, sampleCoeff ν a (f j) (x j)) * spinMoment ν l x

/-- Transport of a single window, with all other sample points unchanged. -/
def mark (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (j : Fin n) (x : Fin n → Site) : ℝ :=
  let y := latticePoint a.val (x j);
  -(amplitude ν (meshRadius a) * fderiv ℝ (f j) y y) *
    (∏ k ∈ Finset.univ.erase j, sampleCoeff ν a (f k) (x k)) * spinMoment ν l x

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑' x, term ν a l f x

def motion (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑' x, ∑ j, mark ν a l f j x

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    (l : Fin n → Fin 2) (f : Fin n → RealTest)

theorem mark_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (j : Fin n) (x : Fin n → Site) :
    mark ν a l f j x =
      term ν a l (Function.update f j (generator (f j))) x + 3 * term ν a l f x := by
  have he : (∏ k ∈ Finset.univ.erase j,
      sampleCoeff ν a (Function.update f j (generator (f j)) k) (x k)) =
      ∏ k ∈ Finset.univ.erase j, sampleCoeff ν a (f k) (x k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  unfold term mark
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), he, Function.update_self,
    ← Finset.mul_prod_erase _ (fun k => sampleCoeff ν a (f k) (x k)) (Finset.mem_univ j)]
  simp only [sampleCoeff, generator_apply]
  ring

theorem hasSum_term (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ) :
    HasSum (term ν (spacing t) l f) (RealWord (boxLaw hν S t) l f) :=
  Mesh.hasSum_moment (lattice_scaled hS
    (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg)) (spacing t) l f

theorem hasSum_mark (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (j : Fin n) :
    HasSum (mark ν (spacing t) l f j)
      (RealWord (boxLaw hν S t) l (Function.update f j (generator (f j))) +
        3 * RealWord (boxLaw hν S t) l f) := by
  apply ((hasSum_term l (Function.update f j (generator (f j))) hν hS t).add
    ((hasSum_term l f hν hS t).mul_left 3)).congr_fun
  exact mark_eq l f ν (spacing t) j

theorem value_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ) :
    value ν (spacing t) l f = RealWord (boxLaw hν S t) l f :=
  (hasSum_term l f hν hS t).tsum_eq

theorem motion_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ) :
    motion ν (spacing t) l f = variation (boxLaw hν S t) l f +
      n * 3 * RealWord (boxLaw hν S t) l f := by
  have h := hasSum_sum (s := Finset.univ) (fun j _ => hasSum_mark l f hν hS t j)
  simpa only [motion, variation, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h.tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice
end
