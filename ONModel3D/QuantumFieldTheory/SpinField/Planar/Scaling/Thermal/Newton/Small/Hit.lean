module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Small.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Average
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Result

/-! Estimate ordinary bridges reaching a small translated cube by
the overlap of the two conditional expectations on that same cube.
No regularity of a depleted row is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction Newton.Contact
open scoped Classical ENNReal Topology

variable {x y z : Site} {d r N : ℕ}

def cube (z : Site) (r : ℕ) := (box r).image (z + ·)

theorem mem_cube : x ∈ cube z r ↔ x-z ∈ box r := by
  rw [cube, Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun h => ⟨x-z,h,add_sub_cancel _ _⟩

def rate (b : Band) (r d : ℕ) := 1200 * (r : ℝ) / d * axial (XY.freeState b) d

theorem rate_pos (b : Band) (hr : 1 ≤ r) (hrd : 2*r ≤ d) : 0 < rate b r d := by
  have hd : 0 < d := by omega
  have hr' : 0 < r := hr
  exact mul_pos (by positivity) (free_axial_pos (in_band b.property).1 _)

private theorem face (b : Band) (hr : 1 ≤ r) (hrd : 2*r ≤ d)
    (hx : x-z ∉ box (10*d)) (i : Fin 2) :
    ∀ᶠ N : ℕ in atTop, Face.overlap (XY.freeLaw b (box N)) (cube z r) i x x ≤ rate b r d / 2 := by
  have hdx : (d:ℝ) ≤ ‖x-z‖ :=
    (Nat.cast_le.mpr (by omega : d ≤ 10 * d)).trans (not_le.mp (mt mem_box_norm.mpr hx)).le
  have hu := overlap_le (free_regular (in_band b.property)) i
    (S := cube z r) (fun _ hy => mem_cube.mp hy) hr hrd hdx
  have hp := rate_pos b hr hrd
  have hh : Face.overlap (XY.freeState b) (cube z r) i x x < rate b r d / 2 := by
    unfold rate at hp ⊢
    simp only [div_eq_mul_inv] at hp hu ⊢
    linarith only [hp,hu]
  exact ((Face.tendsto_overlap (nonneg b) eventually_subset_box _ _ _ _).eventually
    (gt_mem_nhds hh)).mono fun _ h => h.le

def toll (b : Band) (N r : ℕ) (z x y : Site) :=
  ∑' w : List ↥(box N), (touches r z ((x,y),w) : ℝ≥0∞) *
    Record.Contact.word (nonneg b) N (x,y) w

theorem hit (b : Band) (hr : 1 ≤ r) (hrd : 2*r ≤ d)
    (hx : x-z ∉ box (10*d)) (hy : y-z ∉ box (10*d)) :
    ∀ᶠ N : ℕ in atTop, toll b N r z x y ≤ ENNReal.ofReal (rate b r d) := by
  have hout : x ∉ cube z r := fun h => hx (Cut.box_subset (by omega : r ≤ 10*d) (mem_cube.mp h))
  have hout' : y ∉ cube z r := fun h => hy (Cut.box_subset (by omega : r ≤ 10*d) (mem_cube.mp h))
  filter_upwards [eventually_subset_box {x,y},eventually_all.mpr (face b hr hrd hx),
    eventually_all.mpr (face b hr hrd hy)] with N hN h₁ h₂
  let a : ↥(box N) := ⟨x,hN (by simp)⟩
  let c : ↥(box N) := ⟨y,hN (by simp)⟩
  refine le_trans ?_ (through_bound (nonneg b) (box N) (cube z r) a c
    hout hout' (fun i => ⟨h₁ i,h₂ i⟩))
  refine tsum_le_tsum fun w => ?_
  have h : x ∈ box N ∧ y ∈ box N := ⟨a.property,c.property⟩
  simp only [touches, Record.Contact.word,dite_eq_left h]
  split
  · rename_i he
    obtain ⟨u,hu,hz⟩ := he
    rw [Nat.cast_one,one_mul,visits,ite_eq_right (fun hn => hn u hu
      ((mem_observedSites _ _ _).mpr (mem_cube.mpr hz)))]
  · rw [Nat.cast_zero,zero_mul]
    exact zero_le

theorem toll_le (b : Band) (N r : ℕ) (z x y : Site) :
    toll b N r z x y ≤ ENNReal.ofReal (kernel b x y) := by
  refine le_trans ?_ ((Record.Contact.word_total (nonneg b) N (x,y)).le.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · refine tsum_le_tsum fun w => ?_
    rw [touches]
    split <;> simp
  · unfold freeResponse
    split
    · rename_i h
      exact Arrival.response_le (nonneg b) le_rfl (⟨x,h.1⟩ : ↥(box N)) ⟨y,h.2⟩
    · exact kernel_nonneg ..

theorem split_toll (b : Band) (x y z : Site) (hr : 1 ≤ r) (hrd : 2*r ≤ d) :
    ∀ᶠ N : ℕ in atTop, toll b N r z x y ≤
      ENNReal.ofReal (localCost b z d x y + localCost b z d y x + rate b r d) := by
  have hp := (rate_pos b hr hrd).le
  by_cases hx : x-z ∈ box (10*d)
  · refine .of_forall fun N => (toll_le ..).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [localCost,ite_eq_left hx]
    exact (le_add_of_nonneg_right (local_nonneg ..)).trans (le_add_of_nonneg_right hp)
  by_cases hy : y-z ∈ box (10*d)
  · refine .of_forall fun N => (toll_le ..).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : localCost b z d y x = kernel b x y := (ite_eq_left hy).trans (kernel_comm b y x)
    rw [he]
    exact (le_add_of_nonneg_left (local_nonneg ..)).trans (le_add_of_nonneg_right hp)
  exact (hit b hr hrd hx hy).mono fun _ h => h.trans (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (add_nonneg (local_nonneg ..) (local_nonneg ..))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small
end
