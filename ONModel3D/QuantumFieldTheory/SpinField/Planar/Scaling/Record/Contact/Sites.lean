module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Packing

/-! Spatial tests on the common word range. The extra endpoint
margin at a meeting pays for moving to its grid center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Critical Thermal.Length
open scoped Classical

variable {N C i j t : ℕ} {a A : ℝ} {x z : Site}

@[expose] noncomputable def common (u v : Leg N) : Finset Site :=
  (u.2.toFinset.image Subtype.val) ∩ (v.2.toFinset.image Subtype.val)

/-- Common sites with all four endpoints in the required annulus. -/
@[expose] noncomputable def interior (C : ℕ) (a A : ℝ) (j : ℕ) (u v : Leg N) : Finset Site :=
  (common u v).filter fun x =>
    x ∈ box (C * 2^j) ∧ u.1 ∈ ends (2*a) (A-a) j x ∧ v.1 ∈ ends (2*a) (A-a) j x

@[expose] noncomputable def meeting (C : ℕ) (a A : ℝ) (j : ℕ) (u v : Leg N) : ℕ :=
  if (interior C a A j u v).Nonempty then 1 else 0

@[expose] noncomputable def count (C : ℕ) (a A : ℝ) (j t : ℕ) (u v : Leg N) : ℕ :=
  packing t (interior C a A j u v)

theorem meeting_le (C : ℕ) (a A : ℝ) (j t : ℕ) (u v : Leg N) :
    meeting C a A j u v ≤ count C a A j t u v := by
  unfold meeting
  split
  · exact one_le_packing t ‹_›
  · exact Nat.zero_le _

theorem count_le (C : ℕ) (a A : ℝ) (j t : ℕ) (u v : Leg N) :
    count C a A j t u v ≤ (box (C * 2^j)).card :=
  (packing_le t _).trans (Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2.1)

private theorem shifted {y : Site} (h : ‖y-x‖ ∈ Set.Icc (2*a * 2^j) ((A-a) * 2^j))
    (hx : ‖x-z‖ ≤ a * 2^j) : ‖y-z‖ ∈ Set.Icc (a * 2^j) (A * 2^j) := by
  have hm := dist_triangle_right y x z
  have hu := dist_triangle y x z
  simp only [dist_eq_norm] at hm hu
  constructor
  · linarith only [hm,hx,h.1]
  · linarith only [hu,hx,h.2]

private theorem shifted_visit {u : Leg N} (h : u.1 ∈ ends (2*a) (A-a) j x)
    (hu : x ∈ u.2.toFinset.image Subtype.val)
    (hx : x-z ∈ box (2^i)) (hi : (2:ℝ)^i ≤ a * 2^j) (ht : 2^i ≤ t) :
    visit a A j t z u = 1 := by
  have hm : ‖x-z‖ ≤ a * 2^j := (mem_box_norm.mp hx).trans (by simpa using hi)
  obtain ⟨he,hh,hk⟩ := Finset.mem_filter.mp h
  obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hu
  unfold visit
  apply ite_eq_left
  exact ⟨Finset.mem_filter.mpr ⟨he,shifted hh hm,shifted hk hm⟩,
    y,List.mem_toFinset.mp hy,hyx.symm ▸ Cut.box_subset ht hx⟩

theorem count_grid (C : ℕ) (A : ℝ) (hij : i ≤ j)
    (hi : (2:ℝ)^i ≤ a * 2^j) (ht : 2^i ≤ t) (u v : Leg N) :
    count C a A j (2^i) u v ≤ ∑ z ∈ grid C i j, visit a A j t z u * visit a A j t z v := by
  let Z := (grid C i j).filter fun z => visit a A j t z u * visit a A j t z v = 1
  have hc : count C a A j (2^i) u v ≤ Z.card := by
    refine packing_cover fun x hx => ?_
    obtain ⟨hc,hm,hu,hv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hz,hw⟩ := Finset.mem_inter.mp hc
    obtain ⟨z,hZ,hx⟩ := grid_cover hij hm
    refine ⟨z,Finset.mem_filter.mpr ⟨hZ,?_⟩,hx⟩
    rw [shifted_visit hu hz hx hi ht,shifted_visit hv hw hx hi ht,one_mul]
  refine hc.trans ?_
  calc
    _ = ∑ _ ∈ Z, (1 : ℕ) := by simp
    _ = ∑ z ∈ Z, visit a A j t z u * visit a A j t z v :=
      Finset.sum_congr rfl fun _ h => (Finset.mem_filter.mp h).2.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
