module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Count

/-! At least one crossing at each of n radii is forced by a hit.
All translates of a radius-r cube about a given crossing are charged
to its own band. The bands for distinct radii are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Arrival Critical NonGaussian.Bridge NonGaussian.Height.Crossing
open StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {N r t n k L : ℕ} {a b : ↥(box N)} {z : Site}
  {q : ↥(box N) → ℝ} {w : List ↥(box N)}

def shell (r t k : ℕ) : Finset Site :=
  band (fun u => ‖u‖ + 2*r - t) (k * (4 * (r:ℝ))) (4*r) (box (2*t+r))

theorem shell_sum (hr : 1 ≤ r) (t n : ℕ) (F : Site → ℝ) (hF : ∀ u, 0 ≤ F u) :
    (∑ k ∈ Finset.range n, ∑ u ∈ shell r t k, F u) ≤ ∑ u ∈ box (2*t+r), F u := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hF u)
    intro u hu
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp h).1
  · intro i _ j _ hij
    have hu : 0 < 4*(r:ℝ) := by positivity
    rcases lt_or_gt_of_ne hij with h|h
    · exact bands_disjoint _ _ hu h
    · exact (bands_disjoint _ _ hu h).symm

theorem crossing {hb : 0 ≤ β} (hr : 1 ≤ r) (hL : 2 ≤ L) (ht : k*(4*r) ≤ t)
    (ha : ¬ cube z (L*t) a) (hw : ordinary (freeGraph hb (box N)) q a b w ≠ 0)
    (hh : ∃ x ∈ w, cube z t x) :
    ∃ y ∈ w, ∀ v ∈ box r, y.val-z-v ∈ shell r t k := by
  have ht' := Nat.mul_le_mul_right t hL
  have hf : ¬ cube z (t+k*(4*r)) a :=
    fun h => ha (Cut.box_subset (show t+k*(4*r) ≤ L*t by omega) h)
  obtain ⟨x,hx,hx'⟩ := hh
  obtain ⟨y,hy,hu,hl⟩ := Linear.crossing hf hw
    ⟨x,hx,Cut.box_subset (Nat.le_add_right ..) hx'⟩
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht'' : (k:ℝ)*(4*r) ≤ t := by exact_mod_cast ht
  push_cast at hu hl
  refine ⟨y,hy,fun v hv => Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,?_,?_⟩⟩
  · push_cast
    linarith only [hu,ht'',norm_sub_le (y.val-z) v,mem_box_norm.mp hv]
  · linarith only [hl,hr',norm_le_norm_sub_add (y.val-z) v,mem_box_norm.mp hv]
  · linarith only [hu,hr',norm_sub_le (y.val-z) v,mem_box_norm.mp hv]

theorem count {hb : 0 ≤ β} (hq : 0 ≤ q) (hr : 1 ≤ r) (hL : 2 ≤ L) (ht : n*(4*r) ≤ t)
    (ha : ¬ cube z (L*t) a) (b : ↥(box N)) :
    (n:ℝ) * (((box r).card:ℝ) * (visit (freeGraph hb (box N)) q a b (cube z t)).toReal) ≤
      ∑ u ∈ box (2*t+r), (visit (freeGraph hb (box N)) q a b (cube (z+u) r)).toReal := by
  let G := freeGraph hb (box N)
  let F (u : Site) := (visit G q a b (cube (z+u) r)).toReal
  refine le_trans ?_ (shell_sum hr t n F (fun _ => ENNReal.toReal_nonneg))
  have hc (k : ℕ) (hk : k ∈ Finset.range n) :
      ((box r).card:ℝ) * (visit G q a b (cube z t)).toReal ≤ ∑ u ∈ shell r t k, F u := by
    have hl := (Nat.mul_le_mul_right (4*r) (Finset.mem_range.mp hk).le).trans ht
    exact Linear.cover G hq (fun _ hw hh => crossing hr hL hl ha hw hh)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
