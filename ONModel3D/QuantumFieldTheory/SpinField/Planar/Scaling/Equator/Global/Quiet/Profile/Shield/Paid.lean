module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Paid

/-! The regions of paid readings may lie strictly inside the
endpoint regions of a screen. The free reference volumes can be
chosen after its outer cut has been located. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory StatisticalMechanics Stress.Fixed
open Price (Paid Charged)

variable {Ω I J : Finset Site} {a : Site → ℝ} {R d : ℕ} {M N ε : ℝ} {X Y : Observable}

theorem Price.Paid.mean_bound (hp : Paid I a X M) (hi : I ⊆ Ω) : |Price.mean Ω a X| ≤ M := by
  obtain ⟨P,_,_,h₀,h₁⟩ := (hp.charge hi (Finset.Subset.refl _)).representative
  have hu : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  have he : Price.mean Ω a X = Price.mean Ω a P := by
    simpa only [mul_one] using h₁ 1 hu (fun _ _ _ => rfl)
  rw [he]
  refine le_trans ?_ h₀
  rw [Price.mean_eq,Price.mean_eq,abs_div,abs_of_pos (Price.mass_pos ..)]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans_eq ?_)
    (Price.mass_pos ..).le
  simp only [abs_mul,abs_of_pos (Price.weight_pos ..)]

theorem Price.Paid.charged_left (hp : Paid I a X M) (hi : I ⊆ Ω) (hr : I ⊆ box R) :
    Charged Ω (Ω ∩ box (8*R)) (Ω ∩ box R) a X M := by
  have hj : I ⊆ Ω ∩ box R := fun _ hx => Finset.mem_inter.mpr ⟨hi hx,hr hx⟩
  exact (hp.extend hj).charge (Finset.inter_subset_inter (Finset.Subset.refl _)
    (Critical.Cut.box_subset (by omega))) Finset.inter_subset_left

theorem Price.Paid.charged_right (hp : Paid I a X M) (hi : I ⊆ Ω)
    (hd : Disjoint I (box d)) (hr : R ≤ d) :
    Charged Ω (Ω \ box R) (Ω \ box d) a X M := by
  have hj : I ⊆ Ω \ box d := fun _ hx => Finset.mem_sdiff.mpr
    ⟨hi hx,Finset.disjoint_left.mp hd hx⟩
  exact (hp.extend hj).charge (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
    (Critical.Cut.box_subset hr)) Finset.sdiff_subset

theorem Shield.Screened.paid (h : Shield.Screened Ω a R d ε)
    (hp : Paid I a X M) (hq : Paid J a Y N) (hi : I ⊆ Ω) (hj : J ⊆ Ω)
    (hr : I ⊆ box R) (hd : Disjoint J (box d)) :
    |Shield.cov Ω a X Y| ≤ ε * M * N := by
  obtain ⟨_,hl,he⟩ := h.pair
  exact he X Y M N (hp.charged_left hi hr) (hq.charged_right hj hd hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
