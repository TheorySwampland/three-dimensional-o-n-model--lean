module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Plateau

/-! If neither path escapes and neither path visits a neighborhood
of an endpoint of its partner, every common site passes the annular
test. This preserves the stronger event needed for packing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Record.Contact
open scoped Classical ENNReal

variable {β T : ℝ} {j N t : ℕ} {V : Annulus}

private theorem annular (hA : (V.C : ℝ) + 1 ≤ V.A - V.a)
    (ha : 2 * V.a * 2^j ≤ (t:ℝ)) (u v : Leg N)
    (hu : u.1 ∈ window j) (h : loss (V.C * 2^j) t u v = 0)
    {x : Site} (hx : x ∈ v.2.toFinset.image Subtype.val) :
    x ∈ box (V.C*2^j) ∧ u.1 ∈ ends (2*V.a) (V.A-V.a) j x := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  have hm : w ∈ v.2 := List.mem_toFinset.mp hw
  have he : w.val ∈ box (V.C*2^j) := by
    have hl : leaves (V.C*2^j) v = 0 := by unfold loss at h; omega
    unfold leaves at hl
    split at hl
    · rename_i hp
      exact hp w hm
    · contradiction
  have hd (z : Site) (hz : z ∈ box (2^j)) (hn : touches t z v = 0) :
      ‖z-w.val‖ ∈ Set.Icc (2*V.a*2^j) ((V.A-V.a)*2^j) := by
    constructor
    · refine ha.trans ?_
      rw [norm_sub_rev]
      by_contra! hlt
      rw [touches,ite_eq_left (show ∃ y ∈ v.2, y.val-z ∈ box t from
        ⟨w,hm,mem_box_norm.mpr hlt.le⟩)] at hn
      contradiction
    · refine (norm_sub_le z w.val).trans
        ((add_le_add (mem_box_norm.mp hz) (mem_box_norm.mp he)).trans ?_)
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (2:ℝ)^j)]
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
  unfold loss at h
  exact ⟨he,Finset.mem_filter.mpr ⟨hu,hd _ h₁ (by omega),hd _ h₂ (by omega)⟩⟩

private theorem retain (hA : (V.C : ℝ) + 1 ≤ V.A - V.a)
    (ha : 2 * V.a * 2^j ≤ (t:ℝ)) (u v : Leg N)
    (hu : u.1 ∈ window j) (hv : v.1 ∈ window j) :
    meet u v ≤ crossing V j u v + loss (V.C*2^j) t u v + loss (V.C*2^j) t v u := by
  have hm : meet u v ≤ 1 := by unfold meet; split <;> decide
  by_cases h₁ : loss (V.C*2^j) t u v = 0
  · by_cases h₂ : loss (V.C*2^j) t v u = 0
    · have hs : common u v ⊆ interior V.C V.a V.A j u v := by
        intro x hx
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
        obtain ⟨he,hx'⟩ := annular hA ha u v hu h₁ hr
        exact Finset.mem_filter.mpr ⟨hx,he,hx',(annular hA ha v u hv h₂ hl).2⟩
      rw [crossing,ite_eq_left hs,h₁,h₂,add_zero,add_zero]
      have he : interior V.C V.a V.A j u v = common u v :=
        Finset.Subset.antisymm (Finset.filter_subset _ _) hs
      rw [meeting,he,meet]
    · omega
  · omega

theorem retain_bound (hb : 0 ≤ β) (hA : (V.C : ℝ) + 1 ≤ V.A - V.a)
    (ha : 2 * V.a * 2^j ≤ (t:ℝ)) (hT : 0 ≤ T)
    (hfar : one hb j (leaves (N := N) (V.C*2^j)) ≤ ENNReal.ofReal T)
    (hnear : ∀ z ∈ box (2^j), one hb j (touches (N := N) t z) ≤ ENNReal.ofReal T) :
    (pair hb j (meet (N := N))).toReal ≤ (pair hb j (crossing V j (N := N))).toReal +
      2 * (sumWeight hb j N * (3 * T)) := by
  let f := loss (N := N) (V.C*2^j) t
  have hf : Bounded f := ⟨3,loss_one _ _⟩
  have hg : Bounded (fun u v => f v u) := ⟨3,fun _ _ => loss_one ..⟩
  have hx : Bounded (crossing V j (N := N)) := ⟨1,crossing_one V j⟩
  have hh : Bounded (fun u v => crossing V j u v + f u v) :=
    ⟨4,fun u v => Nat.add_le_add (crossing_one V j u v) (loss_one ..)⟩
  have hu : Bounded (fun u v => crossing V j u v + f u v + f v u) :=
    ⟨7,fun u v => Nat.add_le_add (Nat.add_le_add (crossing_one V j u v) (loss_one ..))
      (loss_one ..)⟩
  have he := pair_restrict hb hu (retain hA ha)
  rw [pair_add hb j hh hg,pair_add hb j hx hf,pair_swap hb j f] at he
  rw [two_mul,← add_assoc]
  have hl := loss_cost hb hT hfar hnear
  exact he.trans (add_le_add (add_le_add le_rfl hl) hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
