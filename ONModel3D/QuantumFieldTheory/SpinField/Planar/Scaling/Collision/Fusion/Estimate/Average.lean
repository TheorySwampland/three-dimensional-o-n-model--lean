module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic

/-! Average first in the second endpoint, then in the first. Positivity of
the charge coefficients pays for replacing each averaging set by the whole
inner window. All three sets are fixed during the averaging. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open NonGaussian

variable {ν : State} {r R : ℕ} {x u : Site} {U V Y Q : Finset Site}
  {δ L T s F D : ℝ}

private theorem row_lower (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < δ)
    (hs : 0 < s) (hf : 0 < F) (hD : 0 < D) (hV : δ * s ≤ V.card)
    (hv : V ⊆ Q) (hy : Y ⊆ Q)
    (h : ∀ v ∈ V, L ≤ F * s * H ν x u v + D * ∑ y ∈ Y, H ν x y u) :
    L ≤ (F/δ + D) * ∑ y ∈ Q, H ν x u y := by
  have hn := fun y => H_nonneg hν x u y
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hv (f := H ν x u) (fun i _ _ => hn i)
  have h₂ : (∑ y ∈ Y, H ν x y u) ≤ ∑ y ∈ Q, H ν x u y := by
    refine (Finset.sum_congr rfl (g := H ν x u) (fun y _ => Bridge.fourPoint_comm_right
      _ _ _ y u)).le.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hy (fun i _ _ => hn i)
  have hp : 0 < (V.card:ℝ) := (mul_pos hd hs).trans_le hV
  have h₃ : F * s ≤ (V.card:ℝ) * (F / δ) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]
    exact (show F * s * δ = δ * s * F by ring).le.trans (mul_le_mul_of_nonneg_right hV hf.le)
  have h₄ := Finset.card_nsmul_le_sum V _ L h
  rw [nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₄
  apply le_of_mul_le_mul_left _ hp
  refine h₄.trans ((add_le_add
    (mul_le_mul h₃ h₁ (Finset.sum_nonneg (fun _ _ => hn _)) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hD.le) hp.le)).trans_eq ?_)
  ring

private theorem total_lower (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < δ)
    (hs : 0 < s) (hf : 0 < F) (hD : 0 < D) (hL : 0 ≤ L)
    (hU : δ * s ≤ U.card) (hV : δ * s ≤ V.card)
    (hu : U ⊆ Q) (hv : V ⊆ Q) (hy : Y ⊆ Q)
    (h : ∀ u ∈ U, ∀ v ∈ V, L ≤ F * s * H ν x u v + D * ∑ y ∈ Y, H ν x y u) :
    δ * s * L ≤ (F/δ + D) * ∑ u ∈ Q, ∑ y ∈ Q, H ν x u y := by
  have hu' := Finset.card_nsmul_le_sum U _ L
    (fun u hu => row_lower hν hd hs hf hD hV hv hy (h u hu))
  rw [nsmul_eq_mul,← Finset.mul_sum] at hu'
  refine (mul_le_mul_of_nonneg_right hU hL).trans (hu'.trans ?_)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hu
    (fun u _ _ => Finset.sum_nonneg fun y _ => H_nonneg hν _ _ _)) (by positivity)

theorem window_lower (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hr : 0 < r) (hd : 0 < δ) (hf : 0 < F) (hD : 0 < D) (hL : 0 < L)
    (hU : δ * (r:ℝ)^3 ≤ U.card) (hV : δ * (r:ℝ)^3 ≤ V.card)
    (hpatch : ∀ u ∈ U, ∀ v ∈ V, Apart r δ u v Y)
    (h : ∀ u ∈ U, ∀ v ∈ V,
      L * (r:ℝ)^3 * (A ν R * B ν R) ≤ F * (r:ℝ)^3 * H ν (far R) u v +
        D * ∑ y ∈ Y, H ν (far R) y u)
    (hrefl : Reflection ν) (hsep : 4*r ≤ R) {w : Site → ℝ} (hw : Window r w) :
    (δ * L / (F/δ + D))^2 * A ν R^2 ≤ M ν r R w := by
  have hs : 0 < (r:ℝ)^3 := by positivity
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hd hs).trans_le hU))
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hd hs).trans_le hV))
  have hA := A_pos hν hR
  have hB : 0 < B ν R := Qualification.amplitude_pos hν _
  have hY : Y ⊆ box (5*r/2) := (hpatch u hu v hv).near.trans
    (Critical.Cut.box_subset (by omega))
  have hall := total_lower hν hd hs hf hD (by positivity) hU hV
    (fun i hi => (hpatch i hi v hv).left)
    (fun j hj => (hpatch u hu j hj).right) hY h
  have hl : (r:ℝ)^6 * B ν R * (δ * L / (F/δ + D) * A ν R) ≤
      ∑ i ∈ box (5*r/2), ∑ j ∈ box (5*r/2), H ν (far R) i j := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀' (by positivity)]
    exact (le_of_eq (by ring)).trans hall
  have hm := (pow_le_pow_left₀ (by positivity) hl 2).trans (hrefl _ _ hr hsep w hw)
  rw [mul_pow,mul_pow (δ * L / _)] at hm
  exact le_of_mul_le_mul_left hm (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
