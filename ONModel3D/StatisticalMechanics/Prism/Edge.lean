module

public import ONModel3D.StatisticalMechanics.Prism.Transfer

/-! The two-row law at the bond with i rows to its left and j to its
right. The single-row and edge marginals are normalized by the free
partition function (ising-ii/prism/bridge.md, lines 3–8 and 42–52). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Transfer

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def density (i j : ℕ) : C(X × X,ℝ) :=
  ⟨fun z => A.state i z.1 * (A.T z.1 z.2 * A.state j z.2),
    ((A.state i).continuous.comp continuous_fst).mul
      (A.continuous_link.mul ((A.state j).continuous.comp continuous_snd))⟩

theorem density_apply (i j : ℕ) (z : X × X) :
    A.density i j z = A.state i z.1 * (A.T z.1 z.2 * A.state j z.2) := rfl

theorem density_pos (i j : ℕ) (z : X × X) : 0 < A.density i j z :=
  mul_pos (A.state_pos i z.1) (mul_pos (A.T_pos z.1 z.2) (A.state_pos j z.2))

theorem density_swap (i j : ℕ) (x y : X) :
    A.density i j (x,y) = A.density j i (y,x) := by
  simp only [density_apply,A.symm y x]
  ac_rfl

theorem integrate_right (i j : ℕ) (x : X) :
    (∫ y, A.density i j (x,y) ∂A.ρ) = A.state i x * A.state (j+1) x := by
  simp only [density_apply,integral_const_mul,state_succ_apply]

theorem integrate_left (i j : ℕ) (y : X) :
    (∫ x, A.density i j (x,y) ∂A.ρ) = A.state (i+1) y * A.state j y := by
  simp_rw [A.density_swap i j]
  rw [integrate_right,mul_comm]

theorem integral_density (i j : ℕ) :
    (∫ z, A.density i j z ∂A.ρ.prod A.ρ) = A.partition (i+1+j) := by
  rw [integral_prod _ ((A.density i j).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp only [integrate_right]
  rw [show i+1+j=i+(j+1) by omega,← state_pairing]
  rfl

def edgeDensity (i j : ℕ) : C(X × X,ℝ) :=
  ⟨fun z => A.density i j z / A.partition (i+1+j),
    (A.density i j).continuous.div_const _⟩

theorem edgeDensity_pos (i j : ℕ) (z : X × X) : 0 < A.edgeDensity i j z :=
  div_pos (A.density_pos i j z) (A.partition_pos _)

theorem integral_edgeDensity (i j : ℕ) :
    (∫ z, A.edgeDensity i j z ∂A.ρ.prod A.ρ) = 1 := by
  simp only [edgeDensity,ContinuousMap.coe_mk,integral_div,integral_density,
    div_self (A.partition_pos _).ne']

def edge (i j : ℕ) : ProbabilityMeasure (X × X) :=
  ⟨(A.ρ.prod A.ρ).withDensity (fun z => ENNReal.ofReal (A.edgeDensity i j z)), by
    constructor
    have hi : Integrable (A.edgeDensity i j) (A.ρ.prod A.ρ) :=
      (A.edgeDensity i j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hp : 0 ≤ᵐ[A.ρ.prod A.ρ] (A.edgeDensity i j) :=
      Eventually.of_forall fun z => (A.edgeDensity_pos i j z).le
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hp,integral_edgeDensity,ENNReal.ofReal_one]⟩

theorem integral_edge (i j : ℕ) (F : X × X → ℝ) :
    (∫ z, F z ∂(A.edge i j).toMeasure) =
      (∫ z, F z * A.density i j z ∂A.ρ.prod A.ρ) / A.partition (i+1+j) := by
  change (∫ z, F z ∂(A.ρ.prod A.ρ).withDensity
    (fun z => ENNReal.ofReal (A.edgeDensity i j z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (A.edgeDensity i j).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (A.edgeDensity_pos i j z).le, smul_eq_mul, mul_comm]
  exact (mul_div_assoc _ _ _).symm

theorem integral_edge_pair (i j : ℕ) (F : C(X × X,ℝ)) :
    (∫ z, F z ∂(A.edge i j).toMeasure) =
      (∫ x, ∫ y, F (x,y) * A.density i j (x,y) ∂A.ρ ∂A.ρ) / A.partition (i+1+j) := by
  rw [integral_edge, integral_prod (fun z : X × X => F z * A.density i j z) ((F.continuous.mul
    (A.density i j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]

def mean (i j : ℕ) (F : C(X,ℝ)) : ℝ :=
  (∫ x, F x * (A.state i x * A.state j x) ∂A.ρ) / A.partition (i+j)

theorem edge_first (i j : ℕ) (F : C(X,ℝ)) :
    (∫ z, F z.1 ∂(A.edge i j).toMeasure) = A.mean i (j+1) F := by
  rw [integral_edge,integral_prod (fun z : X × X => F z.1 * A.density i j z) (((F.continuous.comp continuous_fst).mul
    (A.density i j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const_mul,integrate_right,mean,show i+1+j=i+(j+1) by omega]

theorem edge_second (i j : ℕ) (F : C(X,ℝ)) :
    (∫ z, F z.2 ∂(A.edge i j).toMeasure) = A.mean (i+1) j F := by
  rw [integral_edge,integral_prod_symm (fun z : X × X => F z.2 * A.density i j z) (((F.continuous.comp continuous_snd).mul
    (A.density i j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const_mul,integrate_left,mean]

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
