module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Distant

/-! A distant terminal point may already have a depleted radius.
Its remaining factor can be dropped only on the upper-bound side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} {x y z : Site}

local notation "G" => freeGraph betaChi_pos.le Λ

open NearLeg (width)
variable {a b : ↥Λ} {ρ : ℝ}

theorem pair_le (h0 : (0:Site) ∈ Λ) (hu : q ≤ 1)
    (a b x : ↥Λ) (hx : q x = 1) :
    pairResponse G q a b x ≤
      Real.sqrt (q a) * (state q h0).visit x.val a.val b.val := by
  have hs (y : ↥Λ) : retract h0 y.val = y := Subtype.ext (retract_val h0 y.property)
  simp only [state,State.ofGraph,State.visit,map_div,map_pow,map_mul,relabel_evaluation,hs]
  rw [pairResponse_eq,hx,mul_one,← Current.fourier_inv,inv_div]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (hu b))) (fourier_nonneg _ ((G).weaken_nonneg _) _)

theorem far (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D : Finset ↥Λ} {o i},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Pristine ν q D → points D = block o i →
    ∀ a b : ↥Λ, (∀ x ∈ D, (2:ℝ)^i ≤ dist b.val x.val) →
      (∑ x ∈ D, pairResponse (freeGraph betaChi_pos.le Λ) q a b x) ≤
        C * width ν ρ i * ∑ x ∈ D, response (freeGraph betaChi_pos.le Λ) q a x := by
  obtain ⟨C,hC,hh⟩ := distant hν hρ hρ'
  refine ⟨C,hC,?_⟩
  intro Λ q D o i h0 hq hu h he a b hd
  let _ : ∀ t, IsFiniteMeasure (family (freeGraph betaChi_pos.le Λ) q a (retract h0) t) :=
    fun t => Marked.law_finite _ _ _ hq
  have hm {x} (hx : x ∈ block o i) : x ∈ points D := he.symm ▸ hx
  have ht := hh (h.flow hq hu h0 a) (h.interior hν hu h0)
    (o := o) (i := i) (by rw [he]) b.val
    (fun x hx => by
      have h' := hd _ (in_set h0 (hm hx))
      rwa [retract_val h0 (points_mem (hm hx))] at h')
    (fun _ hx => pair_full hν hu h0 (points_mem (hm hx)) b.property)
    (fun _ hx _ hz => visit_full hν hu h0 (points_mem (hm hx)) b.property
      (points_mem (hm hz)))
  rw [← he,mass_points hq h0] at ht
  refine le_trans ?_ ht
  rw [points,Finset.sum_image (fun _ _ _ _ heq => Subtype.ext heq)]
  exact Finset.sum_le_sum fun x hx => pair_le h0 hu a b x (h.clean x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
