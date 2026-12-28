module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Moment

/-! Assemble the marked third moment and the background estimates in
the temperature of each row. The first-scale amplitude is bounded
below by its value at the left endpoint of the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B M Window Slope)
open Collision.Fusion.Estimate (far unit H Reflection Apart first_bound_at absorb)

variable {ν : State} {r R : ℕ} {x u : Site} {U V Y Q : Finset Site}
  {δ L T s F D : ℝ}

private theorem row_lower (hν : Active ν) (hd : 0 < δ)
    (hs : 0 < s) (hf : 0 < F) (hD : 0 < D) (hV : δ * s ≤ V.card)
    (hv : V ⊆ Q) (hy : Y ⊆ Q)
    (h : ∀ v ∈ V, L ≤ F * s * H ν x u v + D * ∑ y ∈ Y, H ν x y u) :
    L ≤ (F/δ + D) * ∑ y ∈ Q, H ν x u y := by
  have hn := fun y => hν.H_nonneg x u y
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

private theorem total_lower (hν : Active ν) (hd : 0 < δ)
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
    (fun u _ _ => Finset.sum_nonneg fun y _ => hν.H_nonneg _ _ _)) (by positivity)

private theorem averaged_lower (hν : Active ν) (hR : 0 < R)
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
  have hA := hν.A_pos hR
  have hB : 0 < B ν R := hν.amplitude_pos _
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

theorem two_scale {ρ : Slope} (hp : Patch D ρ) (ht : Triple D ρ) : TwoScale D ρ := by
  intro C hC
  obtain ⟨δ,c,Z,hδ,hc,hZ,hp⟩ := hp C hC
  obtain ⟨K,hK,ht⟩ := ht C hC δ hδ
  let b := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have hb : 0 < b := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  have hC' := zero_lt_one.trans_le hC
  have hL : 0 < δ*c/4 := by positivity
  obtain ⟨F,hF,hf⟩ := first_bound_at ρ hK (div_pos hb hC') hL
  refine ⟨(δ * (δ*c/4) / (F/δ+Z))^2,by positivity,?_⟩
  filter_upwards [hp,ht] with i hi hi'
  intro β j h w hw
  let ν := XY.freeState β
  have hν : Active ν := Active.band β
  have hr := reflection hν
  have he := exposure_at (in_band β.property).1.le ρ
  have hij := h.separated
  obtain ⟨U,V,Y,hU,hV,hY,hpatch⟩ := hi β j h
  have hsep : 4 * 2^i ≤ 2^j := by
    rw [show 4 * 2^i = 2^(i+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₀ : 0 < 2^i := by positivity
  have h₁ : 0 < 2^j := by positivity
  refine averaged_lower hν h₁ h₀ hδ hF hZ hL (U := U) (V := V) (Y := Y)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hU)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hV)
    (fun u hu v hv => (hpatch u hu v hv).1) ?_ hr hsep hw
  intro u hu v hv
  obtain ⟨ha,hy⟩ := hpatch u hu v hv
  let I := unit ν (2^i) (2^j)
  let T := A ν (2^j) * B ν (2^j)
  let x := far (2^j)
  have hI : 0 < I := hν.unit_pos h₀ h₁
  have hT : 0 < T := mul_pos (hν.A_pos h₁) (hν.amplitude_pos _)
  have heq : A ν (2^i) * B ν (2^j)^2 = I*T := by
    have := hν.A_pos h₁
    unfold T I unit
    field_simp
  rw [heq] at hy
  have ht' := hi' β j h
  let L := K * T * (((2:ℝ)^i)^(ρ.val:ℝ) * I)^3
  obtain ⟨Ω,inst,μ,fin,W,hm,h₄,h₅⟩ :=
    he x u v Y (2^i) L (by unfold L; positivity)
      (ht' u v Y ha) (ht' v u Y ha.swap) (c * (I*T) / 2) (by positivity)
  have hl : b / C ≤ ((2^i:ℕ):ℝ)^(ρ.val:ℝ) * I := by
    refine (div_le_div_of_nonneg_right (Ratio.floor β.property (le_refl 1)) hC'.le).trans ?_
    simpa only [Nat.cast_pow,Nat.cast_two] using hν.unit_floor_at hC h.records
  have h₆ : NearLeg.MarkedLaw μ W Y 3 (2^i) (ρ.val)
      (max (K*T*(((2^i:ℕ):ℝ)^(ρ.val:ℝ)*I)^3) (H ν x u v)) := by
    rw [Nat.cast_pow,Nat.cast_two]
    exact h₅
  exact absorb hc hI hT (by simpa only [Nat.cast_pow,Nat.cast_two] using hY)
    hy h₄ (hf h₀ ha.near hT hI hl hm h₆)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
