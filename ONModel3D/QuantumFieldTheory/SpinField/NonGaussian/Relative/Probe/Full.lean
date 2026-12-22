module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale

/-! The two-probe lower bound in the free state. Under the same vanishing hypothesis as the budget, the existing annular transfer can be applied directly to the endpoint sum in the forward-box estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Threshold Bridge Qualification Long.Outward
open Critical (Spacing slidingConstant slidingConstant_pos)
open NearLeg (width width_pos factor factor_pos)
open StatisticalMechanics (free_unique)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {i R L : ℕ} {x y w : Site} {δ d κ ρ C : ℝ} {E S T U V : Finset Site}

def Large (R : ℕ) (S : Finset Site) := (R:ℝ)^3 / 4 ≤ S.card

theorem full (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      κ * boxDensity ν (2^i) ≤ axial ν (2^i) →
      ∀ U V : Finset Site, U ⊆ box (8*2^i) → V ⊆ box (8*2^i) → Large (2^i) U → Large (2^i) V →
        c * boxSum ν (2^i) * duration ν ρ i ≤ ∑ x ∈ U, ∑ y ∈ V, fourPoint ν 0 0 x y := by
  obtain ⟨L,δ,_,hδ,hh⟩ := inner_fraction hν hρ hρ' hC hκ
  obtain ⟨d,hd,hl⟩ := multiple_lower hν hκ (3 * multiplier L)
  have hp := price_pos L hd
  have hc := zero_lt_one.trans_le hC
  refine ⟨δ*d^2/(128*price L d)*(δ/C),by positivity,?_⟩
  have he := loss_small hν hF hW L (by positivity : 0 < δ*d^2/32)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually he,
    eventually_ge_atTop 1] with n hn hn'
  intro hreg hhi A B ha hb huo hvo
  have hw : width ν ρ n ≤ C * amplitude ν (2^n) :=
    (Long.Range.dyadicWeight_le_weight ..).trans
      ((Long.Range.regular_iff_weight (by positivity)).mp hreg)
  have ht : 0 < δ/C * width ν ρ n := mul_pos (div_pos hδ hc) (width_pos hν ρ n)
  have hs : δ/C * width ν ρ n ≤ δ * amplitude ν (2^n) :=
    (mul_le_mul_of_nonneg_left hw (div_pos hδ hc).le).trans_eq (by field_simp)
  have hr : 0 < (2:ℕ)^n := by positivity
  have hg := hl _ hr (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)) hhi
  refine le_trans (le_of_eq ?_) (aggregate hν hr ht hδ hp huo hvo (hn A B ha hb) ?_)
  · unfold duration
    push_cast
    ring
  intro x hx y hy
  obtain ⟨S,hS,hsize,hz⟩ := hh n hn' hreg hhi y
  exact transfer_point hν hr hd hg (ha hx) (hb hy) hS hsize ht (fun z hz' => hs.trans (hz z hz'))

theorem translate (hν : IsFreeBoundaryState betaChi ν)
    {A : ℝ} (h : ∀ U V : Finset Site, U ⊆ box (8*R) → V ⊆ box (8*R) →
      Large R U → Large R V → A ≤ ∑ x ∈ U, ∑ y ∈ V, fourPoint ν 0 0 x y)
    (o : Site) (hu : ∀ x ∈ U, x-o ∈ box (8*R)) (hv : ∀ y ∈ V, y-o ∈ box (8*R))
    (hU : Large R U) (hV : Large R V) :
    A ≤ ∑ x ∈ U, ∑ y ∈ V, fourPoint ν o o x y := by
  let f := fun x : Site => x-o
  have hi : Function.Injective f := fun _ _ e => sub_left_inj.mp e
  have hs {S : Finset Site} (hS : Large R S) : Large R (S.image f) := by
    rwa [Large,Finset.card_image_of_injective _ hi]
  refine (h (U.image f) (V.image f) (Finset.image_subset_iff.mpr hu)
    (Finset.image_subset_iff.mpr hv) (hs hU) (hs hV)).trans_eq ?_
  simp only [Finset.sum_image hi.injOn,NearLeg.Mirror.center hν o,f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
