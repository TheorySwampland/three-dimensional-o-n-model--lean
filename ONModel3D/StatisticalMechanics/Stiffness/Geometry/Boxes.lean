module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Spread
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.OddPath
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Positivity

/-! A long path in the two-step neighbourhood of two kinds of obstacles selects,
from a list fixed in advance, a family of separated boxes which all contain
obstacles of one kind. The families come from the tree of boxes in
continuity/scalar-variance/path.md, and are used in continuity/road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated spreadCount spreadEnergy mem_cell_iff)
open scoped Classical

variable {C S T : Finset Site} {r R : ℕ} {x y u : Site}

/-- The sites within a given distance of a set. -/
def near (L : Set Site) (d : ℕ) : Set Site := {z | ∃ w ∈ L, dist z w ≤ (d:ℝ)}

/-- Every distance up to half the extent occurs along the component of a path. -/
theorem cluster_spread {D : Set Site} (h : (linked D).Reachable x y) (hR : (R:ℝ) ≤ dist x y) :
    ∀ p ∈ cluster D x, ∀ a : ℕ, 2*a ≤ R → ∃ q ∈ cluster D x, dist p q = (a:ℝ) := by
  obtain ⟨z, hz, hd⟩ := Scalar.graph_intermediate h hR
  exact Scalar.component_spread hz hd

/-- A fixed proportion of separated boxes stays separated after enlargement. -/
theorem separate (hr : 1 ≤ r) (h : Separated r C) (hT : T ⊆ C) :
    ∃ S ⊆ T, T.card ≤ 343 * S.card ∧ Separated (r+2) S := by
  let F := T.powerset.filter (Separated (r+2))
  have hF : F.Nonempty := ⟨∅, by simp [F, Separated]⟩
  obtain ⟨S, hS⟩ := F.exists_maximal hF
  obtain ⟨hST, hsep⟩ := Finset.mem_filter.mp hS.prop
  rw [Finset.mem_powerset] at hST
  refine ⟨S, hST, ?_, hsep⟩
  have hclose : ∀ c ∈ T, ∃ s ∈ S, dist c s ≤ 2*(r:ℝ)+4 := by
    intro c hc
    by_cases hcS : c ∈ S
    · exact ⟨c, hcS, by rw [dist_self]; positivity⟩
    by_contra hn
    push Not at hn
    refine hcS (hS.le_of_ge (y := insert c S) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hc hST), ?_⟩) (Finset.subset_insert c S)
      (Finset.mem_insert_self c S))
    rw [Separated, Finset.coe_insert]
    refine Set.PairwiseDisjoint.insert hsep fun s hs _ => Finset.disjoint_left.mpr fun z hz hz' => ?_
    have h₁ := mem_cell_iff.mp hz
    have h₂ := mem_cell_iff.mp hz'
    have h₃ := hn s hs
    have h₄ := dist_triangle_left c s z
    push_cast at h₁ h₂
    linarith
  have hfew (s : Site) : (T.filter fun c => dist c s ≤ 2*(r:ℝ)+4).card ≤ 343 := by
    let U := T.filter fun c => dist c s ≤ 2*(r:ℝ)+4
    have hU : Separated r U := h.subset
      (Finset.coe_subset.mpr ((Finset.filter_subset _ T).trans hT))
    have hsub : cells r U ⊆ move s (box (7*r)) := by
      intro z hz
      obtain ⟨c, hc, hz⟩ := Finset.mem_biUnion.mp hz
      have h₁ := (Finset.mem_filter.mp hc).2
      have h₂ := mem_cell_iff.mp hz
      have h₃ := dist_triangle z c s
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
      refine mem_cell_iff.mpr ?_
      push_cast
      linarith
    have hc := Finset.card_le_card hsub
    rw [Scalar.cells_card hU, move, Finset.card_map, Pressure.box_card] at hc
    refine Nat.le_of_mul_le_mul_right (hc.trans ?_) (by positivity : 0 < (2*r+1)^3)
    calc _ ≤ (7*(2*r+1))^3 := Nat.pow_le_pow_left (by omega) 3
      _ = _ := by ring
  calc T.card ≤ (S.biUnion fun s => T.filter fun c => dist c s ≤ 2*(r:ℝ)+4).card :=
        Finset.card_le_card fun c hc => by
          obtain ⟨s, hs, hd⟩ := hclose c hc
          exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
    _ ≤ ∑ s ∈ S, 343 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => hfew s)
    _ = _ := by simp [mul_comm]

private theorem clip {c v : Site} (hv : v ∈ move c (box (r+2))) :
    ∃ w ∈ move c (box r), dist v w ≤ 2 := by
  refine ⟨fun i => max (c i - r) (min (c i + r) (v i)), mem_move_box.mpr fun i => ?_, ?_⟩
  · rw [abs_le]
    omega
  · have h := mem_move_box.mp hv
    have : dist v (fun i => max (c i - r) (min (c i + r) (v i))) ≤ ((2:ℕ):ℝ) :=
      dist_le_iff.mpr fun i => by
        have := h i
        rw [abs_le] at *
        push_cast at *
        omega
    simpa using this

/-- Enlarging the boxes changes the inverse-distance sums by a constant. -/
theorem wide_energy {K : ℝ} (h : ∀ u ∈ cells r S, ∑ v ∈ cells r S, (1 + dist u v)⁻¹ ≤ K)
    (hu : u ∈ cells (r+2) S) : ∑ v ∈ cells (r+2) S, (1 + dist u v)⁻¹ ≤ 625 * K := by
  have hc : ∀ v ∈ cells (r+2) S, ∃ w ∈ cells r S, dist v w ≤ 2 := by
    intro v hv
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨w, hw, hd⟩ := clip hv
    exact ⟨w, Finset.mem_biUnion.mpr ⟨c, hc, hw⟩, hd⟩
  choose! φ hφ hd using hc
  have hfib (w : Site) : ((cells (r+2) S).filter fun v => φ v = w).card ≤ 125 := by
    calc _ ≤ (move w (box 2)).card := Finset.card_le_card fun v hv => by
          have h := Finset.mem_filter.mp hv
          rw [mem_cell_iff, ← h.2]
          simpa using hd v h.1
      _ = 125 := by rw [move, Finset.card_map, Pressure.box_card]; norm_num
  calc _ ≤ ∑ v ∈ cells (r+2) S, 5 * (1 + dist (φ u) (φ v))⁻¹ := Finset.sum_le_sum fun v hv => by
        have h₁ := dist_triangle4 (φ u) u v (φ v)
        rw [dist_comm (φ u) u] at h₁
        have h₂ := hd u hu
        have h₃ := hd v hv
        have h₄ := dist_nonneg (x := u) (y := v)
        have h₅ := dist_nonneg (x := φ u) (y := φ v)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
    _ = ∑ w ∈ cells r S, ∑ v ∈ (cells (r+2) S).filter (fun v => φ v = w),
          5 * (1 + dist (φ u) (φ v))⁻¹ := (Finset.sum_fiberwise_of_maps_to hφ _).symm
    _ ≤ ∑ w ∈ cells r S, 625 * (1 + dist (φ u) w)⁻¹ := Finset.sum_le_sum fun w _ => by
        have hp : 0 ≤ (1 + dist (φ u) w)⁻¹ := inv_nonneg.mpr (add_nonneg zero_le_one dist_nonneg)
        have he : ∑ v ∈ (cells (r+2) S).filter (fun v => φ v = w), 5 * (1 + dist (φ u) (φ v))⁻¹ =
            ((cells (r+2) S).filter fun v => φ v = w).card * (5 * (1 + dist (φ u) w)⁻¹) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
        have hf : (((cells (r+2) S).filter fun v => φ v = w).card : ℝ) ≤ 125 := by
          exact_mod_cast hfib w
        rw [he]
        nlinarith
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h _ (hφ u hu)) (by norm_num)

/-- The list depends only on the starting site and the two scales. -/
theorem obstacle_boxes (x : Site) (hr : 1 ≤ r) (hR : 2*r ≤ R) :
    ∃ (k : ℕ) (A : Finset (Finset Site)), 0 < k ∧ 2*r*k^4 ≤ R ∧ R < 32*r*k^4 ∧
      A.card ≤ (2*spreadCount)^k ∧
      (∀ S ∈ A, k ≤ 686*S.card ∧ Separated (r+2) S ∧ ∀ u ∈ cells (r+2) S,
        ∑ v ∈ cells (r+2) S, (1 + dist u v)⁻¹ ≤ 625 * (spreadEnergy * (r:ℝ)^2)) ∧
      ∀ (L₁ L₂ : Set Site) (y : Site), (linked (near (L₁ ∪ L₂) 2)).Reachable x y →
        x ∈ near (L₁ ∪ L₂) 2 → (R:ℝ) ≤ dist x y → ∃ S ∈ A,
          (∀ c ∈ S, ∃ w ∈ L₁, w ∈ move c (box (r+2))) ∨
          (∀ c ∈ S, ∃ w ∈ L₂, w ∈ move c (box (r+2))) := by
  obtain ⟨k, A, hk, hlo, hhi, hcard, hA, hP⟩ := Scalar.exists_spread x hr hR
  let A' := (A.biUnion Finset.powerset).filter fun S => k ≤ 686*S.card ∧ Separated (r+2) S
  refine ⟨k, A', hk, hlo, hhi, ?_, ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
    calc _ ≤ ∑ _C ∈ A, 2^k := Finset.sum_le_sum fun C hC => by
          rw [Finset.card_powerset, (hA C hC).1]
      _ = A.card * 2^k := by simp
      _ ≤ spreadCount^k * 2^k := Nat.mul_le_mul_right _ hcard
      _ = _ := by rw [mul_pow, mul_comm]
  · intro S hS
    obtain ⟨hS, hn, hsep⟩ := Finset.mem_filter.mp hS
    obtain ⟨C, hC, hSC⟩ := Finset.mem_biUnion.mp hS
    exact ⟨hn, hsep, fun u hu => wide_energy
      (fun v hv => (hA C hC).2.2 S (Finset.mem_powerset.mp hSC) v hv) hu⟩
  · intro L₁ L₂ y h hx hxy
    obtain ⟨C, hC, hcp⟩ := hP (cluster (near (L₁ ∪ L₂) 2) x) (mem_cluster_self _ x)
      (cluster_spread h hxy)
    have hlow : ∀ c ∈ C, (∃ w ∈ L₁, w ∈ move c (box (r+2))) ∨
        ∃ w ∈ L₂, w ∈ move c (box (r+2)) := by
      intro c hc
      obtain ⟨p, hp, hpc⟩ := hcp c hc
      obtain ⟨w, hw, hd⟩ := cluster_subset hx hp
      have hwc : w ∈ move c (box (r+2)) := by
        refine mem_cell_iff.mpr ((dist_triangle_left w c p).trans ?_)
        have := mem_cell_iff.mp hpc
        push_cast at *
        linarith
      exact hw.imp (fun h => ⟨w, h, hwc⟩) fun h => ⟨w, h, hwc⟩
    let T₁ := C.filter fun c => ∃ w ∈ L₁, w ∈ move c (box (r+2))
    let T₂ := C.filter fun c => ∃ w ∈ L₂, w ∈ move c (box (r+2))
    have hT : C.card ≤ T₁.card + T₂.card := by
      refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le T₁ T₂)
      exact Finset.mem_union.mpr ((hlow c hc).imp (fun h => Finset.mem_filter.mpr ⟨hc, h⟩)
        fun h => Finset.mem_filter.mpr ⟨hc, h⟩)
    rw [(hA C hC).1] at hT
    have pick {T : Finset Site} (hTC : T ⊆ C) (hk : k ≤ 2*T.card) : ∃ S ∈ A', S ⊆ T := by
      obtain ⟨S, hS, hn, hsep⟩ := separate hr (hA C hC).2.1 hTC
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨C, hC, Finset.mem_powerset.mpr (hS.trans hTC)⟩, by omega, hsep⟩, hS⟩
    rcases le_total T₂.card T₁.card with h | h
    · obtain ⟨S, hS, hs⟩ := pick (T := T₁) (Finset.filter_subset _ _) (by omega)
      exact ⟨S, hS, .inl fun c hc => (Finset.mem_filter.mp (hs hc)).2⟩
    · obtain ⟨S, hS, hs⟩ := pick (T := T₂) (Finset.filter_subset _ _) (by omega)
      exact ⟨S, hS, .inr fun c hc => (Finset.mem_filter.mp (hs hc)).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
