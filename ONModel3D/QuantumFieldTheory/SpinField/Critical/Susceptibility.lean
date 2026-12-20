module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! A variance unit obtained from the dot-product susceptibility of the
chosen infinite-volume state. The same unit is used for every component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Box susceptibility of the full spin, with the origin included. -/
def susceptibility (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  ∑ x ∈ box n, spinTwoPoint ν x

theorem continuous_susceptibility (N : ℕ+) (n : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) => susceptibility ν n) :=
  continuous_finsetSum _ fun x _ => continuous_spinTwoPoint N x

theorem one_le_susceptibility (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (n : ℕ) :
    1 ≤ susceptibility ν n := by
  have h0 : (0 : Site) ∈ box n := by simp [box, Fintype.mem_piFinset]
  simpa only [spinTwoPoint_zero, susceptibility] using
    Finset.single_le_sum (f := spinTwoPoint ν) (fun x _ => hg x) h0

theorem susceptibility_pos (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (n : ℕ) :
    0 < susceptibility ν n :=
  zero_lt_one.trans_le (one_le_susceptibility hg n)

theorem susceptibility_mono (hg : ∀ x, 0 ≤ spinTwoPoint ν x) :
    Monotone (susceptibility ν) := by
  intro m n hmn
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hg i
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  rw [Finset.mem_Icc]
  omega

/-- The coefficient of a single lattice spin, including the cell volume. -/
def amplitude (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  (Real.sqrt ((n : ℝ)^3 * susceptibility ν n))⁻¹

theorem amplitude_pos (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {n : ℕ} (hn : 0 < n) :
    0 < amplitude ν n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos (by exact_mod_cast hn) _)
    (susceptibility_pos hg _)))

theorem amplitude_sq_mul (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {n : ℕ} (hn : 0 < n) :
    (amplitude ν n)^2 * ((n : ℝ)^3 * susceptibility ν n) = 1 := by
  have hp : 0 < (n : ℝ)^3 * susceptibility ν n :=
    mul_pos (pow_pos (by exact_mod_cast hn) _) (susceptibility_pos hg _)
  rw [amplitude, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- Divide the desired coefficient by the cell volume in the definition
of the lattice field. No mesh sequence enters the definition. -/
def varianceUnit (ν : ProbabilityMeasure (SpinConfiguration N))
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (a : Spacing) : Spacing :=
  ⟨amplitude ν (meshRadius a) / a.val^3,
    div_pos (amplitude_pos hg (meshRadius_pos a)) (pow_pos a.property _)⟩

theorem cell_volume_mul_unit (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (a : Spacing) :
    a.val^3 * (varianceUnit ν hg a).val = amplitude ν (meshRadius a) :=
  mul_div_cancel₀ _ (pow_ne_zero 3 a.property.ne')

/-- Component sampling for the exact variance unit. -/
theorem hasSum_component {F : Spacing → SpinConfiguration N → Field N}
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (σ : SpinConfiguration N) (i : Fin N) (f : RealTest) :
    HasSum (fun x : Site => amplitude ν (meshRadius a) *
      (f (latticePoint a.val x) * (σ x).val i)) (F a σ (componentTest i f)) := by
  apply ((hF a).2 σ (componentTest i f)).congr_fun
  intro x
  rw [cell_volume_mul_unit, inner_componentTest]
  rfl

/-- At any site, summing the correlation over displacements inside a
fixed box costs at most the susceptibility of that box. -/
theorem sum_spinTwoPoint_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {n : ℕ} {S : Finset Site} {x : Site} (h : ∀ y ∈ S, y - x ∈ box n) :
    ∑ y ∈ S, spinTwoPoint ν (y - x) ≤ susceptibility ν n := by
  have hi : Set.InjOn (fun y => y - x) (S : Set Site) :=
    fun _ _ _ _ he => sub_left_injective he
  rw [← Finset.sum_image (f := spinTwoPoint ν) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hg i
  intro d hd
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
  exact h y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
