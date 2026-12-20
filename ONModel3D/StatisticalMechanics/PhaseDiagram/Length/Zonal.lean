module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AverageIntegral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.ZonalPolynomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.LatitudeSquare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.FullDegree
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.CircleMoment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HeightLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Quadratic

/-! Normalized zonal harmonics from the circular power, sphere.md
line 80. Orthogonality to polynomials of lower degree follows from
rotation in a single plane, then integration over the stabilizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

variable {N : ℕ+} {i j : Fin N}

/-- A real circular harmonic in a coordinate plane. -/
def harmonic (i j : Fin N) (l : ℕ) (x : SpinSpace N) : ℝ :=
  (((x i : ℂ) + Complex.I * (x j : ℂ))^l).re

theorem continuous_harmonic (i j : Fin N) (l : ℕ) : Continuous (harmonic i j l) := by
  have hc (k : Fin N) : Continuous (fun x : SpinSpace N => (x k : ℂ)) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj k).continuous
  exact Complex.continuous_re.comp (((hc i).add ((hc j).const_mul _)).pow l)

def polarCoord (i j : Fin N) (g : ↥(fixGroup i)) : ℝ := spinAction g.val (pole j) j

theorem polarCoord_continuous (i j : Fin N) : Continuous (polarCoord i j) :=
  (EuclideanSpace.proj j).continuous.comp
    ((continuous_fixAction i).comp (continuous_id'.prodMk continuous_const))

theorem polarCoord_le (i j : Fin N) (g : ↥(fixGroup i)) : |polarCoord i j g| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (spinAction g.val (pole j)) j).trans_eq
    (((spinAction g.val).norm_map _).trans (norm_pole _))

def zonal (i j : Fin N) (l : ℕ) : Polynomial ℝ :=
  zonalPolynomial (uniformFix i).toMeasure (polarCoord i j) l

theorem zonal_one (i j : Fin N) (l : ℕ) : (zonal i j l).eval 1 = 1 :=
  eval_zonalPolynomial_one _ _ _

theorem zonal_two (hij : i ≠ j) (hn : 1 < N.val) (t : ℝ) :
    (zonal i j 2).eval t = second N t := by
  have hsq : (∫ g, (polarCoord i j g)^2 ∂(uniformFix i).toMeasure) = 1 / ((N.val : ℝ) - 1) :=
    fixedAverage_square hij
  have h : (1:ℝ) < N.val := by exact_mod_cast hn
  rw [zonal,eval_zonalPolynomial_two,hsq,second]
  field_simp
  ring

theorem zonal_latitude (hij : i ≠ j) (l : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (zonal i j l).eval t = fixedAverage i (harmonic i j l) (latitude i j t) := by
  rw [zonal,eval_zonalPolynomial _ _ (polarCoord_continuous i j).measurable
    (polarCoord_le i j) l ht,fixedAverage]
  apply integral_congr_ae
  filter_upwards with g
  have hj : spinAction g.val (latitude i j t) j = Real.sqrt (1-t^2) * polarCoord i j g := by
    have he : spinAction g.val (pole i) = pole i := spinAction_fix g
    simp [latitude,map_add,map_smul,he,pole_apply,hij.symm,polarCoord]
  rw [harmonic,hj,spinAction_coord,latitude_apply_left hij]

theorem zonal_spin (hij : i ≠ j) (l : ℕ) (s : Spin N) :
    (zonal i j l).eval (s.val i) = fixedAverage i (harmonic i j l) s.val := by
  have ht : s.val i ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere s)
  obtain ⟨U,hu,he⟩ := exists_fix_latitude hij s
  rw [zonal_latitude hij l ht,← fixedAverage_apply i _ U hu (latitude i j (s.val i)),he]

theorem zonal_orthogonal (hij : i ≠ j) {l : ℕ} (Q : Polynomial ℝ) (hQ : Q.natDegree < l) :
    (∫ t, (zonal i j l).eval t * Q.eval t ∂heightLaw i) = 0 := by
  rw [integral_heightLaw i (fun t => (zonal i j l).eval t * Q.eval t)
    ((zonal i j l).continuous.mul Q.continuous)]
  simp_rw [zonal_spin hij l]
  rw [integral_fixedAverage_mul i (continuous_harmonic i j l) Q.continuous]
  exact integral_coord_pow_mul_polynomial hij Q hQ

theorem natDegree_zonal (hij : i ≠ j) (l : ℕ) : (zonal i j l).natDegree = l :=
  natDegree_eq_of_orthogonal (ae_heightLaw i) (heightLaw_pos hij)
    (natDegree_zonalPolynomial_le _ _ l) (zonal_one i j l) (zonal_orthogonal hij)

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
