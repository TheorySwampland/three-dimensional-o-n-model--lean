module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Bounded budgets restrict the discrete shape and trap normalized
geometric data in a compact set with strictly positive radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Compact

open QFTInfra.Foundation Critical Set

theorem finite_shapes (M : ℝ) :
    {s : Shape | 1 + (endpoints s : ℝ) + (marks s : ℝ) ≤ M}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  let decode (q : Fin (N + 1) × (Σ k : Fin (N + 1), Fin k.val → Fin (N + 1))) :
      Shape := (q.1.val, ⟨q.2.1.val, fun i => (q.2.2 i).val⟩)
  refine (finite_range decode).subset fun s hs => ?_
  have hsum : 1 + (endpoints s : ℝ) + (marks s : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt hs hN
  have he : endpoints s ≤ N := by
    exact_mod_cast (show (endpoints s : ℝ) ≤ (N : ℝ) by
      linarith only [hsum, Nat.cast_nonneg (α := ℝ) (marks s)])
  have hm : marks s ≤ N := by
    exact_mod_cast (show (marks s : ℝ) ≤ (N : ℝ) by
      linarith only [hsum, Nat.cast_nonneg (α := ℝ) (endpoints s)])
  have hleg : s.1 ≤ N := by unfold endpoints at he; omega
  have hchain : s.2.1 ≤ N := by unfold endpoints at he; omega
  have hmark (i : Chain s) : s.2.2 i ≤ N := by
    refine (Nat.le_succ _).trans ((Finset.single_le_sum
      (f := fun j : Chain s => s.2.2 j + 1) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hm)
  exact ⟨(⟨s.1, Nat.lt_succ_of_le hleg⟩, ⟨⟨s.2.1, Nat.lt_succ_of_le hchain⟩,
    fun i => ⟨s.2.2 i, Nat.lt_succ_of_le (hmark i)⟩⟩), rfl⟩

theorem finite_budget_shapes (B M : ℝ) :
    {s : Shape | ∃ x : Data s, budget B x ≤ M}.Finite :=
  (finite_shapes M).subset fun _ ⟨x, hx⟩ => (budget_ge B x).trans hx

/-- The compact interval of permitted fundamental radii, as positive spacings. -/
def radiusWindow (M : ℝ) : Set Spacing :=
  Subtype.val ⁻¹' Icc (Real.exp (-M / Volume.unitVolume)) 1

/-- A product of compact windows for the centers, fundamental radii and colors. -/
def window (s : Shape) (M : ℝ) : Set (Data s) :=
  (univ.pi fun _ => Metric.closedBall (0 : Point 2) 1 ×ˢ (radiusWindow M ×ˢ univ)) ×ˢ
    (univ.pi fun _ => Metric.closedBall (0 : Point 2) 1 ×ˢ radiusWindow M)

theorem isCompact_radiusWindow (M : ℝ) : IsCompact (radiusWindow M) := by
  rw [radiusWindow, Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact isCompact_Icc
  · exact fun x hx => ⟨⟨x, (Real.exp_pos _).trans_le hx.1⟩, rfl⟩

theorem isCompact_window (s : Shape) (M : ℝ) : IsCompact (window s M) := by
  unfold window
  apply IsCompact.prod
  · refine isCompact_univ_pi fun _ => ?_
    exact (isCompact_closedBall _ _).prod
      ((isCompact_radiusWindow M).prod ((finite_univ : (univ : Set (Fin 2)).Finite).isCompact))
  · exact isCompact_univ_pi fun _ =>
      (isCompact_closedBall _ _).prod (isCompact_radiusWindow M)

theorem mem_window {s : Shape} {B M : ℝ} (hB : 0 < B) (x : Data s)
    (hd : diameter B x = 1) (h0 : ∃ i, center x i = 0) (hM : budget B x ≤ M) :
    x ∈ window s M := by
  obtain ⟨k, hk⟩ := h0
  have hCenter (i : Node s) : center x i ∈ Metric.closedBall (0 : Point 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Collision.norm_le_radius _).trans
    rw [Stress.Geometry.interaction_radius, ← hd]
    simpa only [hk, sub_zero, diameter] using Volume.distance_le (center x) (size B x) i k
  have hSize (i : Node s) : size B x i ∈ Icc (Real.exp (-M / Volume.unitVolume)) 1 :=
    ⟨size_lower hB x hd hM i, hd ▸ Volume.size_le (center x) (size B x) i⟩
  refine ⟨mem_pi.mpr fun i _ => ?_, mem_pi.mpr fun i _ => ?_⟩
  · exact ⟨hCenter (.inl i), hSize (.inl i), mem_univ _⟩
  · let w : Mark s := ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩
    refine ⟨hCenter (.inr w), ?_⟩
    change (x.2 i).2.val ∈ Icc (Real.exp (-M / Volume.unitVolume)) 1
    simpa only [size, w, pow_zero, mul_one] using hSize (.inr w)

theorem mem_window_of_empty {s : Shape} [IsEmpty (Node s)] (M : ℝ) (x : Data s) :
    x ∈ window s M :=
  ⟨mem_pi.mpr fun i _ => isEmptyElim (.inl i : Node s),
    mem_pi.mpr fun i _ => isEmptyElim (.inr ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩ : Node s)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Compact
end
