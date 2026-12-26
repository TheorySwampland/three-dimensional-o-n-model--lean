module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap

/-! Recenter the directed window at the negative site. After
exchanging the two charge groups every term has the same positive
two-point denominator, including the terminal double insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling.Collision

variable {ν : State}

private theorem background_eq (hν : IsFreeBoundaryState betaChi ν) (x y u w : Site) :
    Bridge.background ν (x-u) (w-u) (y-u) = U ν x y u w / twoPoint ν (x-u) := by
  have he : Bridge.fourPoint ν (x-u) (y-u) 0 (w-u) = U ν x y u w := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    simpa only [sub_add_cancel,zero_add] using
      (Residence.fourPoint_translate (β := betaChi) (x-u) (y-u) 0 (w-u) u).symm
  rw [Bridge.background,Bridge.fourPoint_swap,Bridge.fourPoint_comm_left,he]
  rfl

theorem cancel (hν : IsFreeBoundaryState betaChi ν) (x y u : Site) (E : Finset Site)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ w ∈ E, m ≤ Bridge.background ν (x-u) 0 (w-u))
    (hhi : ∀ w ∈ E, (∑ z ∈ E, Bridge.background ν (x-u) (z-u) (w-u)) ≤ M) :
    m * (∑ w ∈ E, U ν x y u w) ≤ 4 * M * U ν x y u u := by
  have hi : Set.InjOn (fun z : Site => z-u) E := fun _ _ _ _ h => sub_left_inj.mp h
  have hc := (Threshold.directed_window hν (x-u) (y-u)).cancel
    (Long.Outward.background_pos_or_zero hν (x-u)) (E.image (fun z => z-u)) hm hM
    (by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact hlo w hw)
    (by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.sum_image hi]
      exact hhi w hw)
  have he := background_eq hν x y u u
  rw [sub_self] at he
  rw [Finset.sum_image hi,he] at hc
  simp only [background_eq hν x y u,← Finset.sum_div,← mul_div_assoc] at hc
  exact (div_le_div_iff_of_pos_right (Threshold.twoPoint_pos hν (x-u))).mp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
