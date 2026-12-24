module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mean

/-! Two interior cubes witnessing the quantitative separation estimate
of large-charge/chargecriterion.md (4), given the axial lower comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory
open Critical (pointDecayConstant)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r R L M : ℕ} {ε C : ℝ}

theorem separated_of_radius (hν : IsFreeBoundaryState β ν)
    (hposition : ∀ x : Site, axial ν (∑ i, (x i).natAbs) ≤ kernel ν x)
    (hr : 0 < r) (hrR : 14*r ≤ R) (hL : 0 < L) (h : R ≤ L*r)
    (hLM : L ≤ M) (hvol : L^3 ≤ M) (hmag : 27 * pointDecayConstant * (L : ℝ)^3 ≤ M)
    (hlow : mass ν R / (box R).card / 2 ≤ axial ν (14*r)) :
    Separated ν M R (Cube.left r) (Cube.right r) := by
  have hc := (Cube.card_le_mul hL h).trans (Nat.mul_le_mul_right _ hvol)
  have hfar : (R : ℤ) ≤ M * (r : ℤ) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ hLM)
  refine ⟨⟨Cube.center r,r,rfl,rfl⟩,Cube.subset_left (by omega),Cube.subset_right (by omega),
    by rwa [Cube.card_left],by rwa [Cube.card_right],?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hx' := Cube.coord_left hx
    exact hfar.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  · intro y hy
    have hy' := Cube.coord_right hy
    exact hfar.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  · intro x hx x' hx'
    refine ⟨Cube.diff (a := -Cube.center r) (r := r) (by omega) hx hx',fun i => ?_⟩
    have hu := Cube.coord_left hx
    exact (Cube.diameter (a := -Cube.center r) (r := r) hx hx' i).trans_lt (by omega)
  · intro y hy y' hy'
    refine ⟨Cube.diff (a := Cube.center r) (r := r) (by omega) hy hy',fun i => ?_⟩
    have hu := Cube.coord_right hy
    exact (Cube.diameter (a := Cube.center r) (r := r) hy hy' i).trans_lt (by omega)
  · intro x hx y hy
    exact hlow.trans ((axial_antitone hν (Cube.cross hx hy).2).trans (hposition (x-y)))
  · intro x hx y hy
    have hz := (Cube.cross hx hy).1
    exact charge_upper_of_position hν hposition (by omega) hc (by omega)
  · intro x hx y hy
    have hz := (Cube.cross hx hy).1
    exact magnetic_upper_of_coordinate hν hr (by omega) h hmag (by omega)

theorem exists_separated_of_position (hν : IsFreeBoundaryState β ν)
    (hposition : ∀ x : Site, axial ν (∑ i, (x i).natAbs) ≤ kernel ν x)
    (hε : 0 < ε) (hC : 1 ≤ C) :
    ∃ M : ℕ, 0 < M ∧ ∀ R, M ≤ R → Regular (mass ν) ε C R →
      ∃ D E : Finset Site, Separated ν M R D E := by
  obtain ⟨L,hL,h⟩ := axial_lower_regular hν hε hC
  obtain ⟨B,hB⟩ := exists_nat_gt (27 * pointDecayConstant * (L : ℝ)^3)
  let M := L + L^3 + B
  have hLM : L ≤ M := by unfold M; omega
  have hBM : B ≤ M := by unfold M; omega
  refine ⟨M,hL.trans_le hLM,?_⟩
  intro R hR hreg
  obtain ⟨r,hr,hrR,hu,hlow⟩ := h R (hLM.trans hR) hreg
  exact ⟨_,_,separated_of_radius hν hposition hr hrR hL hu hLM
    (by unfold M; omega) (hB.le.trans (Nat.cast_le.mpr hBM)) hlow⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
