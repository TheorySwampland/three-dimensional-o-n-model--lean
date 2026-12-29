module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Forest

/-! Uniform integrability with the magnetic positions held fixed.
Increasing the exponent of the unpinned forest a little controls the
excess above a fixed cutoff at every lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

open Exclusion.Wall (inflate floorCost floorCost_nonneg)

variable {I : Type} [Fintype I] [DecidableEq I] {a C d ε : ℝ} {K : ℕ}

private theorem free_tail (I : Type) [Fintype I] [DecidableEq I] (M : ℕ)
    (hK : 0 < K) (ha : 0 < a) (he : exponent a K < 3)
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ L > (0:ℝ), ∀ R : ℕ, 0 < R → ∀ V : (I → LatticeBond) → ℝ,
      Dominated M R K a C V → mass M R (fun x => max 0 (|V x| - L)) ≤ ε := by
  have hg : 0 < 1 + 1 / (K : ℝ) := by positivity
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ hg).mpr he)
  have he' : exponent b K < 3 := (lt_div_iff₀ hg).mp hb'
  let N := Fintype.card I
  let B := (C * (2 * Thermal.Dose.Forest.cost M (exponent b K))) ^ N *
    (size N ^ N * size N ^ (-(gain b K * N)))
  have hc := cost_pos M (exponent_pos (ha.trans hb) K) he'
  have hs := size_pos N
  have hB : 0 < B := by unfold B; positivity
  let η := ε / B
  have hη : 0 < η := div_pos hε hB
  let L := floorCost I K a b C η
  refine ⟨L+1,add_pos_of_nonneg_of_pos (floorCost_nonneg I K a b η hC) zero_lt_one,?_⟩
  intro R hR V hV
  obtain ⟨W,hW,h⟩ := inflate hV hC ha hb hη
  have hm : η * mass M R (fun x => |W x|) ≤ ε :=
    (mul_le_mul_of_nonneg_left (hW.mass_bound hR hK hC (ha.trans hb) he') hη.le).trans_eq
      (div_mul_cancel₀ ε hB.ne')
  refine le_trans ?_ hm
  rw [mass,mass,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
    max_le (mul_nonneg hη.le (abs_nonneg _)) ?_) (by positivity)
  rw [sub_le_iff_le_add']
  exact (h x hx).trans (add_le_add (le_add_of_nonneg_right zero_le_one) le_rfl)

theorem uniform_tail (M n p : ℕ) (hK : 0 < K) (ha : 0 < a)
    (he : exponent a K < 3) (hC : 0 < C) (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε) :
    ∃ L > (0:ℝ), ∀ R : ℕ, 0 < R → ∀ y : Fin p → LatticeBond, Spaced R d y →
      ∀ U : (Fin n → LatticeBond) → ℝ, Pinned M R K a C y U →
        mass M R (fun x => max 0 (|U x| - L)) ≤ ε := by
  have hp : 0 < (d^3)^p := by positivity
  obtain ⟨L,hL,h⟩ := free_tail (Fin n ⊕ Fin p) (2*M+2) hK ha he
    (enlarged_pos a hC) (mul_pos hp hε)
  refine ⟨L,hL,fun R hR y hy U hu => ?_⟩
  obtain ⟨V,hV,hv⟩ := hu.lift hR ha.le hC hd hd' hy
  exact le_of_mul_le_mul_left ((hv (fun z => max 0 (|z|-L)) (fun _ => le_max_left ..)).trans
    (h R hR V hV)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
