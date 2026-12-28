module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Test
import NonzeroQFT.SelectionSupport

/-! A finite list of probe centers suffices for the entire reference
comparison at fixed spacing. The inner and outer radii are measured
in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian Filter MeasureTheory
open Contact (away retained separated width physical_width)
open Speed (spacing error)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint exists_box_of_hasCompactSupport)

def scale (ξ τ t : ℝ) : Spacing :=
  ⟨error ξ t ^ τ, Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ⟩

def probe (ξ τ t : ℝ) (p : RealTest) : RealTest := truncate (scale ξ τ t) p

theorem scale_le {ξ τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : (scale ξ τ t).val ≤ 1 :=
  Real.rpow_le_one (Speed.error_pos ξ t).le (Speed.error_le_one ht ξ) hτ.le

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a s : Spacing}
    {p : RealTest} {m : ℕ} {ξ τ : ℝ}

theorem active {x : Fin 2 → Site} (hx : weight ν a (fun _ => truncate s p) x ≠ 0)
    (j : Fin 2) : truncate s p (latticePoint a.val (x j)) ≠ 0 := by
  intro h
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (show sampleCoeff ν a (truncate s p) (x j) = 0
    by rw [sampleCoeff, h, mul_zero])

theorem finite (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (p : RealTest) (m : ℕ) :
    {x : Fin 2 → Site | weight ν a (fun _ => truncate s p) x ≠ 0 ∧
      (m : ℝ) < dist (x 1) (x 0)}.Finite := by
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport a.property (compact s p)
  refine (Fintype.piFinset (fun _ : Fin 2 => box R)).finite_toSet.subset ?_
  intro x hx
  exact Fintype.mem_piFinset.mpr fun j => by_contra fun h => active hx.1 j (hR _ h)

def nodes (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (p : RealTest) (m : ℕ) : Finset (Fin 2 → Site) := (finite ν a s p m).toFinset

theorem mem_nodes {x : Fin 2 → Site} :
    x ∈ nodes ν a s p m ↔
      weight ν a (fun _ => truncate s p) x ≠ 0 ∧ (m : ℝ) < dist (x 1) (x 0) :=
  (finite ν a s p m).mem_toFinset

theorem away_sum (hm : 0 < m) (H : (Fin 2 → Site) → ℝ) :
    away ν a (truncate s p) m H = ∑ x ∈ nodes ν a s p m,
      retained m x * (weight ν a (fun _ => truncate s p) x * H x) := by
  apply tsum_eq_sum
  intro x hx
  by_cases hw : weight ν a (fun _ => truncate s p) x = 0
  · rw [hw, zero_mul, mul_zero]
  have hr : retained m x = 0 := by_contra fun h => hx (mem_nodes.mpr ⟨hw, separated hm h⟩)
  rw [hr, zero_mul]

theorem physical_nodes (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, ∀ x ∈ nodes ν (spacing t) (scale ξ τ t) p (width ξ τ t),
      let y := jointPoint (spacing t) x
      error ξ t ^ τ / 4 < dist (y 1) (y 0) ∧ ∀ j, ‖y j‖ < 3 / error ξ t ^ τ := by
  filter_upwards [physical_width hξ hξ₁ hτ] with t ht x hx
  obtain ⟨hw, hd⟩ := mem_nodes.mp hx
  dsimp only [jointPoint]
  rw [dist_sample_site]
  refine ⟨ht.1.trans (mul_lt_mul_of_pos_left hd (spacing t).property), fun j => ?_⟩
  apply (lt_div_iff₀' (Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ)).mpr
  exact lt_of_not_ge fun h => active hw j (outside _ _ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
