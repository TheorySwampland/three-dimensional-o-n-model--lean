module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Layer

/-! One application of the small-scale estimate compares each inner
label with the average over the common window of the larger cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Classical

variable {β K : ℝ} {N r t B L i : ℕ} {z u : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ}

def price (K : ℝ) (B : ℕ) := (↑(3*B : ℕ) : ℝ)^3 * K * (B:ℝ)^3

theorem terminal (hb : 0 ≤ β) (hq : 0 ≤ q) (a b : ↥(box N)) :
    (visit (freeGraph hb (box N)) q a b (fun _ => True)).toReal =
      response (freeGraph hb (box N)) q a b := by
  let G := freeGraph hb (box N)
  have he : visit G q a b (fun _ => True) = ENNReal.ofReal (response G q a b) := by
    rw [← ordinary_total G hq]
    refine tsum_congr fun w => ?_
    by_cases hw : ordinary G q a b w = 0
    · rw [hw,mul_zero]
    have hh : ∃ x ∈ w, True := ⟨b,List.mem_of_getLast? (ordinary_ends G q hw).2,trivial⟩
    rw [mark,ite_eq_left hh,one_mul]
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (response_nonneg ..))

theorem space (hu : u ∈ cell t r) (ht : L*r ≤ t) : ‖u‖ + (↑(L*r : ℕ) : ℝ) ≤ (↑(10*t : ℕ) : ℝ) := by
  have h := mem_box_norm.mp (Finset.mem_filter.mp hu).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  rw [Nat.cast_mul 10 t,Nat.cast_ofNat]
  linarith only [h,show (↑(L*r : ℕ) : ℝ) ≤ t from Nat.cast_le.mpr ht,Nat.cast_nonneg (α:=ℝ) t]

theorem Root.shift {hb : 0 ≤ β} (h : Root hb K N L i) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (ht : L*2^i ≤ t) (ht' : t ≤ B*2^i)
    (hq : Clear q z (10*t)) (ha : ¬ cube z (10*t) a)
    (hu : u ∈ cell t (2^i)) (hb' : ¬ cube (z+u) (L*2^i) b)
    {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ x, cube (z+u) (3*2^i) x → response (freeGraph hb (box N)) q b x ≤ V) :
    (visit (freeGraph hb (box N)) q a b (cube (z+u) (2^i))).toReal * g β i ≤
      K * ((B:ℝ)^3 * mean hb q a z (3*t)) * V := by
  have hf := space hu ht
  have hgap : ¬ cube (z+u) (L*2^i) a := mt (cube_shift hf) ha
  have hu' : ‖u‖ + (↑(3*2^i : ℕ) : ℝ) ≤ (↑(3*t : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using mem_cell.mp hu
  have ht'' : 3*t ≤ B*(3*2^i) := by
    rw [mul_left_comm B 3]
    exact Nat.mul_le_mul_left _ ht'
  exact (h q (z+u) (hq.shift hf) a b hgap hb' V hV hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mean_shift hb q a hB ht'' hu') hK) hV)

theorem far_label (hb : β ∈ Set.Ioc 0 betaChi) (hL : 4 ≤ L)
    (hq : q ≤ 1) (hb' : ¬ cube z (L*2^i) b)
    (x : ↥(box N)) (hx : cube z (3*2^i) x) :
    response (freeGraph hb.1.le (box N)) q b x ≤ g β i := by
  refine (Arrival.response_le hb.1.le hq _ _).trans ((free_regular hb).le_axis ?_)
  have hl := lt_of_not_ge (mt mem_box_norm.mpr hb')
  have ht := triangle b.val x.val z
  rw [norm_sub_rev b.val x.val] at ht
  have hu : (↑(4*2^i : ℕ) : ℝ) ≤ (↑(L*2^i : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ hL)
  have hm := mem_box_norm.mp hx
  rw [Nat.cast_mul 4,Nat.cast_ofNat] at hu
  rw [Nat.cast_mul 3,Nat.cast_ofNat] at hm
  linarith only [hu,hm,ht,hl]

theorem Root.endpoint (hb : β ∈ Set.Ioc 0 betaChi) (h : Root hb.1.le K N L i)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : 1 ≤ B) (ht : (L+8)*2^i ≤ t) (ht' : t ≤ B*2^i)
    (hq : Clear q z (10*t)) (ha : ¬ cube z (10*t) a) (hb' : cube z (2*t) b) :
    response (freeGraph hb.1.le (box N)) q a b ≤ price K B * mean hb.1.le q a z (3*t) := by
  let G := freeGraph hb.1.le (box N)
  have hm : 0 ≤ mean hb.1.le q a z (3*t) := mean_nonneg _
  have hg : 0 < g β i := free_axial_pos hb.1 _
  have hs : layer z b L t (2^i) ⊆ box (3*t) :=
    fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have ht'' : 3*t ≤ 3*B*2^i := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht'
  have hu := (Nat.mul_le_mul_right (2^i) (Nat.le_add_right L 8)).trans ht
  have hloc (u : Site) (hmem : u ∈ layer z b L t (2^i)) :
      (visit G q a b (cube (z+u) (2^i))).toReal * g β i ≤
        K * ((B:ℝ)^3 * mean hb.1.le q a z (3*t)) * g β i := by
    obtain ⟨hc,hd⟩ := Finset.mem_filter.mp hmem
    exact h.shift hK hB hu ht' hq ha hc hd hg.le (far_label hb hL hq.upper hd)
  apply le_of_mul_le_mul_right _ hg
  rw [← terminal hb.1.le hq.nonneg]
  refine (sum_bound G (A := fun _ => True) (V := K * ((B:ℝ)^3 * mean hb.1.le q a z (3*t)) * g β i) (B := 3*B) (by omega) ht'' hs hg.le (by positivity)
    hq.nonneg (fun _ hw _ => layer_cover (one_le_pow₀ one_le_two) ht ha hb' hw) hloc).trans_eq ?_
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
