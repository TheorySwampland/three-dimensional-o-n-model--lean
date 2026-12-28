module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Endpoint

/-! Apply the one-root estimate once more to a cover of the target.
Its second endpoint now has the uniform interior bound obtained on
the very same graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Classical

variable {β K : ℝ} {N r t B L i : ℕ} {z u : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ}

theorem buffer (ht : 4*r ≤ t) (hu : u ∈ box (t+r)) :
    ‖u‖ + (↑(3*r : ℕ) : ℝ) ≤ (↑(2*t : ℕ) : ℝ) := by
  refine (add_le_add (mem_box_norm.mp hu) le_rfl).trans ?_
  exact_mod_cast (show t+r+3*r ≤ 2*t by omega)

theorem Root.product_bound (hb : β ∈ Set.Ioc 0 betaChi) (h : Root hb.1.le K N L i)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : 1 ≤ B) (ht : (L+8)*2^i ≤ t) (ht' : t ≤ B*2^i)
    (hq : Clear q z (10*t)) (ha : ¬ cube z (10*t) a) (hb' : ¬ cube z (10*t) b) :
    (visit (freeGraph hb.1.le (box N)) q a b (cube z t)).toReal * g β i ≤
      price K B ^ 2 * product (freeGraph hb.1.le (box N)) q a b (box (3*t)) (place N z) := by
  let G := freeGraph hb.1.le (box N)
  have hma : 0 ≤ mean hb.1.le q a z (3*t) := mean_nonneg _
  have hmb : 0 ≤ mean hb.1.le q b z (3*t) := mean_nonneg _
  have hp : 0 ≤ price K B := by unfold price; positivity
  have hg : 0 < g β i := free_axial_pos hb.1 _
  have hu := (Nat.mul_le_mul_right (2^i) (Nat.le_add_right L 8)).trans ht
  have hv := (Nat.mul_le_mul_right (2^i) hL).trans hu
  have hs : box (t + 2^i) ⊆ box (3*t) := Cut.box_subset (by omega)
  have ht'' : 3*t ≤ 3*B*2^i := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht'
  have hloc (u : Site) (hmem : u ∈ box (t+2^i)) :
      (visit G q a b (cube (z+u) (2^i))).toReal * g β i ≤
        K * ((B:ℝ)^3 * mean hb.1.le q a z (3*t)) * (price K B * mean hb.1.le q b z (3*t)) := by
    have hm := buffer hv hmem
    have hc : u ∈ cell t (2^i) := by
      refine mem_cell.mpr ?_
      rw [Nat.cast_mul 3,Nat.cast_ofNat,Nat.cast_mul 2,Nat.cast_two] at hm
      linarith only [hm,Nat.cast_nonneg (α:=ℝ) t]
    have hd := mt (cube_shift (a := b) (space hc hu)) hb'
    exact h.shift hK hB hu ht' hq ha hc hd (mul_nonneg hp hmb)
      (fun x hx => h.endpoint hb hK hL hB ht ht' hq hb' (cube_shift hm hx))
  have hV : 0 ≤ K * ((B:ℝ)^3 * mean hb.1.le q a z (3*t)) *
      (price K B * mean hb.1.le q b z (3*t)) := by positivity
  refine (sum_bound G (A := cube z t) (B := 3*B) (by omega) ht'' hs hg.le hV
    hq.nonneg (fun _ _ hh => target_cover _ hh) hloc).trans_eq ?_
  rw [product_eq]
  unfold price mean
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
