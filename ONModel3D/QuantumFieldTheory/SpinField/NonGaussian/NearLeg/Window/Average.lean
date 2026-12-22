module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Move
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Volume

/-! After centering at a fixed inner site, the translated images of the
three mirrors are distinct. Average over those images before summing
over the inner window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Filter Bridge Bridge.Arm Threshold
open StatisticalMechanics (free_unique)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ} {u v y : Site}

def annulus (D : ℕ) : Finset Site := by
  classical
  exact (box (2*D)).filter (Outer D)

theorem mem_annulus {b : Site} : b ∈ annulus D ↔ Outer D b := by
  rw [annulus,Finset.mem_filter,Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two]
  exact ⟨And.right,fun h => ⟨h.2,h⟩⟩

theorem card_annulus (D : ℕ) :
    ((annulus D).card:ℝ) ≤ 160^3 * (Fintype.card (Offset D):ℝ) := by
  have h : (annulus D).card ≤ (box (2*D)).card := Finset.card_filter_le _ _
  rw [box_card] at h
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact_mod_cast h.trans (show (2*(2*D)+1)^3 ≤ 160^3 * (D/32+1)^3 by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _)

theorem inner_volume :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∃ S : Finset Site,
      c * ((2:ℝ)^i)^3 ≤ (S.card:ℝ) ∧ ∀ x ∈ S, Inner i x := by
  obtain ⟨c,hc,h⟩ := Region.cone_volume (by norm_num : (0:ℝ) < 1/100) le_rfl
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h]
    with i hi
  obtain ⟨S,hS,hs⟩ := hi
  refine ⟨S,by simpa using hS,fun x hx => ⟨?_,?_⟩⟩
  · have ht : (2:ℝ)^i / 8 ≤ ‖x‖ := by simpa using (hs x hx).norm_lower
    linarith only [ht]
  · simpa using (hs x hx).norm_upper le_rfl

theorem endpoint_sum (hν : IsFreeBoundaryState betaChi ν) (hi : 5 ≤ i)
    (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hu : (2:ℝ)^i ≤ ‖u‖)
    (hv : Directed D v) (hy : Inner i y) :
    (Fintype.card (Offset D):ℝ) * (fourPoint ν 0 0 u v - 4 * loss ν ρ i D) ≤
      ∑ b ∈ annulus D, visitMoment ν y b := by
  have ht := move_near hν hi hu hy (norm_lower (x := v) (by rw [hv.1]; omega)) hD ρ
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn (fun z : Offset D => y + landing v z)
    (fun _ _ _ _ h => landing_injective D v (add_left_cancel h)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
    exact mem_annulus.mpr (landing_outer hv z hy hd)
  · intro z _
    have he := three_steps hν hi hD hd ρ hy hv z
    rw [fourPoint_comm_right ν 0 0 (landing v z),ResidencePower.fourPoint_shift hν (-y) 0 (landing v z),
      zero_sub,neg_neg,sub_neg_eq_add,add_comm (landing v z)] at he
    linarith only [he,ht]
  · intro b _ _
    rw [free_unique hν free_at_chi]
    exact visitMoment_nonneg betaChi_pos.le y b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
