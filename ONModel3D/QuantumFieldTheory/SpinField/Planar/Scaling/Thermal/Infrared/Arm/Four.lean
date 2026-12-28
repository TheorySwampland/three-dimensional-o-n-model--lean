module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Tail

/-! Two crossings of each colour remain distinct at the doubled inner
wall. Charge their endpoint choices directly to an exponential moment of
the record, with no separate tail summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap.Arm (BondState Bad connected)
open Stress.Fixed.Gap.Arm.Band
open Rewire (probability probability_nonneg)
open Classical

variable {A D : Finset Site} {s L : ℕ} {β δ : ℝ}

theorem double_wall (hs : 1 ≤ s) (hL : 64 * s ≤ L) {ω : BondState A}
    (h : Bad s L ω) : Bad (2*s) L ω := by
  intro i
  obtain ⟨x,hx,y,hy,hn,⟨u,hu,hxu⟩,v,hv,hyv⟩ := h i
  obtain ⟨a,ha,ha'⟩ := hits_inner hs hL hx hu hxu
  obtain ⟨b,hb,hb'⟩ := hits_inner hs hL hy hv hyv
  have hxa := record_sub ha'
  have hyb := record_sub hb'
  exact ⟨a,ha,b,hb,fun hab => hn (trans (trans hxa hab) (symm hyb)),
    ⟨u,hu,trans (symm hxa) hxu⟩,v,hv,trans (symm hyb) hyv⟩

private theorem cover (hs : 1 ≤ s) (hL : 64 * s ≤ L) (ρ : BondState A)
    {p : BondState A → ℝ} (hp : 0 ≤ p) :
    (∑ ω ∈ fiber s L ρ with Bad s L ω, p ω) ≤
      ∑ w ∈ choices s L ρ, ∑ ω ∈ fiber s L ρ with Links ω (four w), p ω := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω hω => ?_
  have hn (w : Pick) (_ : w ∈ choices s L ρ) :
      0 ≤ if Links ω (four w) then p ω else 0 := ite_nonneg (hp _) le_rfl
  by_cases hb : Bad s L ω
  · obtain ⟨w, hw, he⟩ := choose_pairs hs hL hb
    rw [(Finset.mem_filter.mp hω).2] at hw
    rw [ite_eq_left hb]
    exact (ite_eq_left he.links).symm.le.trans (Finset.single_le_sum hn hw)
  · rw [ite_eq_right hb]
    exact Finset.sum_nonneg hn

private theorem at_record (hs : 1 ≤ s) (hL : 64 * s ≤ L)
    (hb : A ⊆ box L) (ha : box L \ box (s - 1) ⊆ A) (hd : A ⊆ D)
    (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (hδ : 0 ≤ δ)
    (hc : Response β A (A ∩ box (2*s)) (A \ box (L/2-1)) δ) (ρ : BondState A) :
    (∑ ω ∈ fiber s L ρ with Bad s L ω, probability β (XY.freeLaw β D) ω) ≤
      (∑ ω ∈ fiber s L ρ, (512 : ℝ) ^ count s L (record s L ω) *
        probability β (XY.freeLaw β D) ω) * (2*δ) ^ 4 := by
  let p := probability (A := A) β (XY.freeLaw β D)
  have hp : 0 ≤ p := fun _ => probability_nonneg hβ _ _
  have he : (∑ ω ∈ fiber s L ρ, (512 : ℝ) ^ count s L (record s L ω) * p ω) =
      (512 : ℝ) ^ count s L ρ * ∑ ω ∈ fiber s L ρ, p ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω hw => by rw [(Finset.mem_filter.mp hw).2]
  have hc' (w : Pick) (hw : w ∈ choices s L ρ) :
      (∑ ω ∈ fiber s L ρ with Links ω (four w), p ω) ≤
        2 ^ count s L ρ * (2*δ) ^ 4 * ∑ ω ∈ fiber s L ρ, p ω :=
    requests hs hL hb ha hd hβ hle hδ hc ρ (four w) (four_ends hw)
  refine (cover hs hL ρ hp).trans ((Finset.sum_le_sum hc').trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, he]
  have hm : 0 ≤ ∑ ω ∈ fiber s L ρ, p ω := Finset.sum_nonneg fun _ _ => hp _
  have hn : ((choices s L ρ).card : ℝ) ≤ (count s L ρ : ℝ) ^ 8 :=
    by exact_mod_cast card_choices s L ρ
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (toll_le (count s L ρ)) hm) (by positivity))
  unfold toll
  ac_rfl

theorem four_bound (hs : 1 ≤ s) (hL : 64 * s ≤ L)
    (hb : A ⊆ box L) (ha : box L \ box (s - 1) ⊆ A) (hd : A ⊆ D)
    (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (hδ : 0 ≤ δ)
    (hc : Response β A (A ∩ box (2*s)) (A \ box (L/2-1)) δ) :
    (∑ ω : BondState A with Bad s L ω, probability β (XY.freeLaw β D) ω) ≤
      (∑ ω : BondState A, (512 : ℝ) ^ count s L (record s L ω) *
        probability β (XY.freeLaw β D) ω) * (2*δ) ^ 4 := by
  have hm (ω : BondState A) (_ : ω ∈ Finset.univ) : record s L ω ∈ Finset.univ :=
    Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := record s L)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := record s L) hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ _ => ?_
  simpa only [fiber, Finset.filter_filter, and_comm] using
    at_record hs hL hb ha hd hβ hle hδ hc ρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
