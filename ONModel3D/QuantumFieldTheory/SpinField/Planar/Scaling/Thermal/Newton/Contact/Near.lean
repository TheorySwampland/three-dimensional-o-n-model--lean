module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Average

/-! For a visit near one endpoint of the other bridge, either
one of the two new endpoints lies nearby or the one-root estimate
applies twice. In the latter case the two row averages factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Filter StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Record.Contact (Leg)
open scoped Classical ENNReal

variable {K : ℝ} {i j t N B L : ℕ} {x y z : Site}

theorem touches_le (b : Band) (j N t : ℕ) (z : Site) :
    one (nonneg b) j (touches (N := N) t z) ≤ ENNReal.ofReal
      (∑ x ∈ box (2^j), ∑ y ∈ box (2^j), hit (nonneg b) N t z (x,y)) := by
  refine one_le _ (fun _ _ _ _ => hit_nonneg _) ?_
  intro x _ y _
  have hf := Record.Contact.word_total (nonneg b) N (x,y)
  have hfin : (∑' w : List ↥(box N), (touches t z ((x,y),w) : ℝ≥0∞) *
      Record.Contact.word (nonneg b) N (x,y) w) ≠ ⊤ := by
    refine ne_of_lt ((tsum_le_tsum (g := Record.Contact.word (nonneg b) N (x,y))
      (fun w => ?_)).trans_lt ?_)
    · rw [touches]
      split <;> simp
    · rw [hf]; exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  unfold hit
  split
  · rename_i h
    simp only [Record.Contact.word,dite_eq_left h,touches,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,tested,le_refl]
  · rename_i h
    simp [Record.Contact.word,h]

private theorem hit_kernel (b : Band) (N t : ℕ) (z x y : Site) :
    hit (nonneg b) N t z (x,y) ≤ kernel b x y := by
  refine (hit_le _).trans ?_
  unfold freeResponse
  split
  · rename_i h
    exact Arrival.response_le (nonneg b) le_rfl (⟨x,h.1⟩ : ↥(box N)) ⟨y,h.2⟩
  · exact kernel_nonneg ..

private theorem hit_product (b : Band) (h : Linear.Root (nonneg b) K N L i)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : 1 ≤ B) (ht : (L+8)*2^i ≤ t) (ht' : t ≤ B*2^i)
    (hx : x ∈ box N) (hy : y ∈ box N) (hz : ∀ u ∈ box (10*t), z+u ∈ box N)
    (ha : x-z ∉ box (10*t)) (hb : y-z ∉ box (10*t)) :
    hit (nonneg b) N t z (x,y) ≤
      (Linear.price K B ^ 2 / g b i) * (average b z t x * average b z t y) := by
  let p : ↥(box N) := ⟨x,hx⟩
  let q : ↥(box N) := ⟨y,hy⟩
  have hr := in_band b.property
  have hp := free_axial_pos hr.1 (2 ^ i)
  have hu : Linear.Clear (N := N) 1 z (10*t) := ⟨zero_le_one,le_rfl,hz,fun _ _ => rfl⟩
  have hm := h.product_bound hr hK hL hB ht ht' hu (a := p) (b := q) ha hb
  rw [Arrival.product_eq, ← Arrival.hit_eq] at hm
  have he : ∀ u ∈ box (3*t), z+u ∈ box N := fun u h =>
    hz u (Cut.box_subset (by omega : 3*t ≤ 10*t) h)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mean_le_average b p he) (mean_le_average b q he) (Linear.mean_nonneg _)
      (average_nonneg ..)) (sq_nonneg _))

theorem near_sum (b : Band) (h : Linear.Root (nonneg b) K N L i)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : 1 ≤ B) (ht : (L+8)*2^i ≤ t) (ht' : t ≤ B*2^i)
    (htR : 3*t ≤ 2^j) (hz : z ∈ box (2^j)) (hN : 2^j + 10*t ≤ N) :
    one (nonneg b) j (touches (N := N) t z) ≤ ENNReal.ofReal
      (2 * ((box (10*t)).card * (4 * slidingConstant * X b (2^j))) +
        (Linear.price K B ^ 2 / g b i) * (9 * slidingConstant * X b (2^j)) ^ 2) := by
  refine (touches_le b j N t z).trans (ENNReal.ofReal_le_ofReal ?_)
  let H := Linear.price K B ^ 2 / g b i
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) (free_axial_pos (in_band b.property).1 _).le
  have hu (x) (hx : x ∈ box (2^j)) (y) (hy : y ∈ box (2^j)) :
      hit (nonneg b) N t z (x,y) ≤ localCost b z t x y + localCost b z t y x +
        H * (average b z t x * average b z t y) := by
    have hh := mul_nonneg hH (mul_nonneg (average_nonneg b z t x) (average_nonneg b z t y))
    by_cases ha : x-z ∈ box (10*t)
    · rw [localCost,ite_eq_left ha]
      exact (hit_kernel ..).trans ((le_add_of_nonneg_right (local_nonneg ..)).trans
        (le_add_of_nonneg_right hh))
    by_cases hb : y-z ∈ box (10*t)
    · have he : localCost b z t y x = kernel b x y :=
        (ite_eq_left hb).trans (kernel_comm b y x)
      rw [he]
      exact (hit_kernel ..).trans ((le_add_of_nonneg_left (local_nonneg ..)).trans
        (le_add_of_nonneg_right hh))
    have hs : box (2^j) ⊆ box N := Cut.box_subset (by omega)
    exact (hit_product b h hK hL hB ht ht' (hs hx) (hs hy) (room hz hN) ha hb).trans
      (le_add_of_nonneg_left (add_nonneg (local_nonneg ..) (local_nonneg ..)))
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hu x hx)).trans ?_
  have hswap := Finset.sum_comm (s := box (2^j)) (t := box (2^j)) (f := localCost b z t)
  have hr : 1 ≤ (2 : ℕ)^j := one_le_pow₀ one_le_two
  rw [two_mul]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  refine add_le_add (add_le_add (local_sum b z t hr) (hswap.symm.le.trans
    (local_sum b z t hr))) ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => average_nonneg ..) (sum_average b hr htR hz) 2) hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
