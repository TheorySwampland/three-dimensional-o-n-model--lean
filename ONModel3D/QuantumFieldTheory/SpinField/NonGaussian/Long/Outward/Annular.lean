module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Mass

/-! The positive fraction of good inner sites holds for every ordinary
endpoint. Both the fraction and the inner multiplier are chosen
before that endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold Bridge Qualification
open NearLeg (factor factor_pos)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {κ ρ C : ℝ}
  {R L i : ℕ}

theorem ring_lower (hν : IsFreeBoundaryState betaChi ν) (hκ : 0 < κ) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : ℕ, 0 < R → Even R → κ * boxDensity ν R ≤ axial ν R →
      ∀ z ∈ ringSites L R, d * boxDensity ν R ≤ twoPoint ν z := by
  obtain ⟨d,hd,h⟩ := multiple_lower hν hκ (3*L)
  refine ⟨d,hd,fun R hR he hl z hz => (h R hR he hl).trans (Charge.twoPoint_axis_le hν ?_)⟩
  rw [Nat.mul_assoc]
  exact Charge.Cube.l1_le (Finset.mem_filter.mp hz).1

theorem inner_fraction (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ (L : ℕ) (δ : ℝ), 0 < L ∧ 0 < δ ∧ ∀ i : ℕ, 1 ≤ i →
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      κ * boxDensity ν (2^i) ≤ axial ν (2^i) → ∀ y : Site,
      ∃ E ⊆ ringSites L (2^i), δ * ((↑(2^i:ℕ):ℝ)^3) ≤ E.card ∧
        ∀ u ∈ E, δ * amplitude ν (2^i) ≤ background ν y 0 u := by
  obtain ⟨B,_,hdrop⟩ := Qualification.residence_drop hν
  obtain ⟨d,hd,hg⟩ := ring_lower hν hκ (span B)
  obtain ⟨M,hM,hT⟩ := endpoint_cubic hν hρ hρ' (zero_lt_one.trans_le hC) hd B
  obtain ⟨c,hc,hk⟩ := ResidencePower.kernel_lower hν (Charge.axial_le_kernel hν) ρ hC B
  obtain ⟨Z,hZ,hh⟩ := NearLeg.control hν hρ hρ'
  let A := max (Z * slidingConstant * C) (max factor ((2*(span B:ℝ)+1)^3))
  have hA : 0 < A := factor_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨δ,hδ,h⟩ := Annulus.many hν hd hA (price_pos hc hd hA hM)
  refine ⟨span B,δ,by unfold span ResidencePower.extent; omega,hδ,fun i hi hr hl => ?_⟩
  have hR : 0 < (2:ℕ)^i := by positivity
  have he : Even ((2:ℕ)^i) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have ha := boxDensity_pos hν hR
  have ht := amplitude_pos hν (2^i)
  have hg' := hg _ hR he hl
  have hp (u) (hu : u ∈ ringSites (span B) (2^i)) (v) (hv : v ∈ ringSites (span B) (2^i)) :
      fourPoint ν 0 0 u v ≤ A * boxDensity ν (2^i) * amplitude ν (2^i) :=
    (regular_pair hν hZ hh hr (mem_ring.mp hu).1 (mem_ring.mp hv).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le) ht.le)
  refine h _ _ _ _ (by positivity) ha ht ⟨?_,hg',?_,hp,?_⟩
  · exact (ring_volume (span B) hR).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  · intro u hu
    exact (NearLeg.point_near hν hR (by linarith only [(mem_ring.mp hu).1,norm_nonneg u])).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ha.le)
  · exact mass_lower hν hR hd ha ht hA hc hM hg' (hdrop i) (hk i hi hr) hp
      (fun b hb => hT i hr b hb (hg' b (sink_mem hb)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
