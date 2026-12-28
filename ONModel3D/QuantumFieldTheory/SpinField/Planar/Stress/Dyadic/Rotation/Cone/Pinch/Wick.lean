module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Staggered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Contraction

/-! # High actual moments on a regularly spaced magnetic chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Pairing Finset
open StatisticalMechanics.PhaseDiagram (spinTwoPoint_zero)

variable {ν : Grid.Law} {s n b : ℕ} {t : Fin 3} {C : ℝ}

def rate (ν : Grid.Law) (C : ℝ) (s : ℕ) := Real.sqrt (2*C*boxDensity ν s)

theorem rate_pos (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hs : 1 ≤ s) :
    0 < rate ν C s :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (boxDensity_pos hν hs))

private theorem pair_le_one (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    twoPoint ν x ≤ 1 := by
  refine (twoPoint_le_axial hν _ 0).trans ((axial_antitone hν (Nat.zero_le _)).trans ?_)
  simp [axial, Threshold.twoPoint_eq, spinTwoPoint_zero]

theorem Rows.spin_bound (h : Rows ν C) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hs : 1 ≤ s) {x : Fin (n+b) → Site}
    (hx : Spaced (n := n) (b := b) t s x) (l : Fin (n+b) → Fin 2) :
    |spinMoment ν l x| ≤ rate ν C s ^ n * outside (rate ν C s) n b ^ b := by
  let A := sameColor l (fun i j => twoPoint ν (x j - x i) / 2)
  have ha (i j) : 0 ≤ A i j ∧ A i j ≤ twoPoint ν (x j - x i) / 2 := by
    have hp := twoPoint_nonneg hν (x j - x i)
    unfold A sameColor
    split <;> constructor <;> linarith
  have hb (i j) : A i j ≤ 1 :=
    (ha i j).2.trans (by linarith [pair_le_one hν (x j - x i)])
  obtain ⟨h₀,hw⟩ := spinMoment_bound hν l x
  rw [abs_of_nonneg h₀]
  refine hw.trans (contract (fun i j => (ha i j).1) hb (rate_pos hν hC hs) ?_)
  intro i
  calc
    _ ≤ (∑ j : Fin n, if i = j then 0 else
          twoPoint ν (x (j.castAdd b) - x (i.castAdd b))) / 2 := by
      rw [sum_div]
      refine sum_le_sum fun j _ => ?_
      split
      · norm_num
      · exact (ha _ _).2
    _ ≤ _ := by
      have hp := mul_pos (mul_pos two_pos hC) (boxDensity_pos hν hs)
      rw [rate, Real.sq_sqrt hp.le]
      exact div_le_div_of_nonneg_right ((hx.row hν i).trans
        (by linarith only [h s hs n])) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
