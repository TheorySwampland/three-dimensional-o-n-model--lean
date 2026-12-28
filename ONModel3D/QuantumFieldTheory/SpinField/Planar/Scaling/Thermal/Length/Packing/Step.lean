module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Row

/-! Sum the ordinary one-root inequality over the disjoint crossing
bands, retaining the exact price of the two box averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Arrival Critical Linear NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {β K V : ℝ} {N i j L t n : ℕ} {a b : ↥(box N)} {z : Site} {q : ↥(box N) → ℝ}

theorem step {hb : 0 < β} (h : Linear.Root hb.le K N L i) (hK : 0 ≤ K) (hL : 4 ≤ L)
    (hr : 4*2^i ≤ t) (ht : n*(4*2^i) ≤ t) (hq : Linear.Clear q z (L*t))
    (ha : ¬ cube z (L*t) a) (hb' : ¬ cube z (L*t) b)
    (hV : 0 ≤ V) (hv : ∀ x, cube z (3*t) x → response (freeGraph hb.le (box N)) q b x ≤ V) :
    (n:ℝ) * (((box (2^i)).card:ℝ) *
      (visit (freeGraph hb.le (box N)) q a b (cube z t)).toReal) * g β i ≤
      K * (((box (3*t)).card:ℝ) * Linear.mean hb.le q a z (3*t)) * V := by
  let G := freeGraph hb.le (box N)
  have hg : 0 < g β i := free_axial_pos hb _
  have hc := count (hb := hb.le) hq.nonneg (one_le_pow₀ one_le_two)
    (show 2 ≤ L by omega) ht ha b
  have hu (u : Site) (hu : u ∈ box (2*t+2^i)) :
      (visit G q a b (cube (z+u) (2^i))).toReal * g β i ≤
        K * Linear.mean hb.le q a (z+u) (3*2^i) * V := by
    have hs := room hL hr hu
    exact h q (z+u) (hq.shift hs) a b (mt (cube_shift hs) ha) (mt (cube_shift hs) hb')
      V hV (fun x hx => hv x (cube_shift (inner hr hu) hx))
  refine (mul_le_mul_of_nonneg_right hc hg.le).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_mean hb.le q a z hr) hK) hV

/-- All factors involving the original graph have disappeared from
the comparison of constants. -/
theorem transfer {hb : 0 < β} (h : Linear.Root hb.le K N L i) (hK : 0 ≤ K) (hL : 4 ≤ L)
    (hn : 1 ≤ n) (ht : n*(4*2^i) ≤ 2^j) {U : ℝ}
    (hu : K * ((box (3*2^j)).card:ℝ) * g β j ≤
      U * (n:ℝ) * ((box (2^i)).card:ℝ) * g β i) : Linear.Root hb.le U N L j := by
  intro q z hq a b ha hb' V hV hv
  let P := (visit (freeGraph hb.le (box N)) q a b (cube z (2^j))).toReal
  let F := Linear.mean hb.le q a z (3*2^j)
  have hF : 0 ≤ F := Linear.mean_nonneg hb.le
  have hi : 0 < g β i := free_axial_pos hb _
  have hj : 0 < g β j := free_axial_pos hb _
  have hc : 0 < ((box (2^i)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hr := (Nat.le_mul_of_pos_left _ hn).trans ht
  have he := step (hb := hb) h hK hL hr ht hq ha hb' hV hv
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) * ((box (2^i)).card:ℝ) * g β i by positivity)
  calc
    _ = ((n:ℝ) * (((box (2^i)).card:ℝ) * P) * g β i) * g β j := by unfold P; ring
    _ ≤ (K * (((box (3*2^j)).card:ℝ) * F) * V) * g β j :=
      mul_le_mul_of_nonneg_right he hj.le
    _ = (K * ((box (3*2^j)).card:ℝ) * g β j) * (F * V) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hu (mul_nonneg hF hV)).trans_eq (by unfold F; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
