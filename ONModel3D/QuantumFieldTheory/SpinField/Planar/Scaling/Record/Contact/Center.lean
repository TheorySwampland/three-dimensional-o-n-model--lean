module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Weight
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Allow all lattice centers within the enlarged observation cube.
A common site yields one center for each offset in the small cube.
An occupation mark is counted at most once per offset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Critical

variable {x z : Site} {t j : ℕ}

@[expose] noncomputable def around (z : Site) (t : ℕ) : Finset Site :=
  (box t).image (z + ·)

@[expose] def centers (V : Annulus) (j : ℕ) : Finset Site := box ((V.C+1) * 2^j)

@[expose] def region (V : Annulus) (j : ℕ) : Finset Site := box ((V.C+2) * 2^j)

theorem around_mem : x ∈ around z t ↔ ‖x-z‖ ≤ (t:ℝ) := by
  rw [around,Finset.mem_image,← mem_box_norm]
  exact ⟨fun ⟨a,ha,he⟩ => by rw [← he,add_sub_cancel_left]; exact ha,
    fun h => ⟨x-z,h,add_sub_cancel ..⟩⟩

theorem around_symm : x ∈ around z t ↔ z ∈ around x t := by
  rw [around_mem,around_mem,norm_sub_rev]

theorem around_card (z : Site) (t : ℕ) : (around z t).card = (box t).card :=
  Finset.card_image_of_injective _ (add_right_injective z)

theorem cube_lower (t : ℕ) : t^3 ≤ (box t).card := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  exact Nat.pow_le_pow_left (by omega) _

theorem cube_upper (B : ℕ) (ht : 1 ≤ t) :
    ((box (B*t)).card : ℝ) ≤ (2*(B:ℝ)+1)^3 * (t:ℝ)^3 :=
  StatisticalMechanics.Stiffness.Compact.box_card_le B ht

theorem around_box {C : ℕ} (hz : z ∈ box (C * 2^j)) (hx : x ∈ around z t)
    (ht : t ≤ 2^j) : x ∈ box ((C+1)*2^j) := by
  rw [mem_box_norm,Nat.add_mul,one_mul,Nat.cast_add,add_comm]
  exact (norm_le_norm_sub_add x z).trans (add_le_add
    ((around_mem.mp hx).trans (Nat.cast_le.mpr ht)) (mem_box_norm.mp hz))

theorem centers_cover (V : Annulus) (hx : x ∈ box (V.C * 2^j)) (ht : t ≤ 2^j) :
    around x t ⊆ centers V j := fun _ hz => around_box hx hz ht

theorem region_cover (V : Annulus) (hz : z ∈ centers V j) (ht : t ≤ 2^j) :
    around z t ⊆ region V j := fun _ hx => around_box hz hx ht

theorem center_sum (V : Annulus) (ht : t ≤ 2^j) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ z ∈ centers V j, ∑ x ∈ around z t, f x) ≤
      ((box t).card : ℝ) * ∑ x ∈ region V j, f x := by
  have he (z : Site) (hz : z ∈ centers V j) :
      (∑ x ∈ around z t, f x) =
        ∑ x ∈ region V j, if z ∈ around x t then f x else 0 := by
    rw [← Finset.sum_filter]
    have hr : (region V j).filter (fun x => z ∈ around x t) = around z t := by
      ext x
      rw [Finset.mem_filter,around_symm (x := z)]
      exact and_iff_right_of_imp (fun h => region_cover V hz ht h)
    rw [hr]
  rw [Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf x)
  have hs : (centers V j).filter (fun z => z ∈ around x t) ⊆ around x t :=
    fun _ h => (Finset.mem_filter.mp h).2
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans_eq (around_card ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
