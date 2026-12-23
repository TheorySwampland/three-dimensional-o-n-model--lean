module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Weak

/-! The mean time around the terminal site seen from the terminal site. The first mark after the start weight is the last mark of the reversed chain, and there the start weight is dominated by local ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

namespace Medium
variable (M : Medium) {σ τ : M.I → ℝ≥0∞} {w : M.I → ℝ≥0∞} {N A B : List (M.I → ℝ≥0∞)}
  {G Ψ h κ φ : Space → ℝ} {α : ℝ≥0∞} {ρ η : ℝ}

/-- The distance from α at the end of the reversed prefix N, before the marks R. -/
def turn (N R : List (M.I → ℝ≥0∞)) (τ : M.I → ℝ≥0∞) (Ψ h : Space → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b, M.raw h b * pre M.graph (Pi.single b 1) N.reverse R τ (fun r => gap (M.watch Ψ b r) α) M.q

theorem pin_reverse (Ψ h : Space → ℝ) : M.pin σ A Ψ B h = ∑ b, M.raw h b *
    load M.graph (Pi.single b 1) (B.reverse ++ M.tag Ψ b :: A.reverse) σ M.q := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [load_reverse _ M.nonneg,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append]

theorem miss_reverse (N : List (M.I → ℝ≥0∞)) : M.miss σ N Ψ h α = ∑ b, M.raw h b *
    final M.graph (Pi.single b 1) N.reverse σ (fun r => gap (M.watch Ψ b r) α) M.q := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [final_reverse _ (measurable_gap (M.measurable_watch Ψ b) α)]

theorem miss_turn : M.miss σ (w :: N) Ψ h α ≤
    M.turn N [w] σ Ψ h α + (M.pin σ [w] Ψ N h + M.pin σ [] Ψ (w :: N) h) := by
  rw [miss_reverse,pin_reverse,pin_reverse,turn,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [List.reverse_cons]
  refine (final_pre M.graph M.nonneg (M.tag Ψ b) α).trans (add_le_add_right (le_of_eq ?_) _)
  simp [List.permutations'Aux]

theorem turn_miss : M.turn N [w] τ Ψ h α ≤
    M.miss τ (w :: N) Ψ h α + (M.pin τ [w] Ψ N h + M.pin τ [] Ψ (w :: N) h) := by
  rw [miss_reverse,pin_reverse,pin_reverse,turn,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [List.reverse_cons]
  refine (pre_le M.graph M.nonneg (M.tag Ψ b) α).trans (add_le_add_right (le_of_eq ?_) _)
  simp [List.permutations'Aux]

theorem turn_miss_nil : M.turn N [] τ Ψ h α ≤ M.miss τ N Ψ h α + M.pin τ [] Ψ N h := by
  rw [miss_reverse,pin_reverse,turn,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have h := pre_le M.graph (σ := Pi.single b 1) (N := N.reverse) (R := []) (τ := τ) M.nonneg
    (M.tag Ψ b) α
  rw [List.append_nil] at h
  refine h.trans (add_le_add_right (le_of_eq ?_) _)
  simp [List.permutations'Aux]

/-- The distance with a light first mark is dominated by the same distance for local ends. -/
theorem turn_light {s : ℝ} {K C : ℝ≥0∞} {α' : ℝ} (hn : ∀ r u y, 0 ≤ r → r ≤ M.q →
    y ∉ M.far G α' ρ η κ κ r → M.light σ κ s K φ y * beat M.graph σ u y r ≤ C * K *
      (M.mark φ y * beat M.graph (M.spot κ) u y r +
        M.spot φ y * ENNReal.ofReal (response M.graph r u y))) :
    M.turn N [M.light σ κ s K φ] σ Ψ h α ≤
      C * K * (M.turn N [M.mark φ] (M.spot κ) Ψ h α + M.turn N [] (M.spot φ) Ψ h α) +
      (∑ b, M.raw h b * mass M.graph (Pi.single b 1) N.reverse
        (fun u r => M.watch Ψ b r * M.lateral G α' ρ η κ φ σ u r) M.q +
      α * part M.graph (M.raw h) N.reverse (M.mark φ) σ (M.far G α' ρ η κ κ) M.q) := by
  have hpart : part M.graph (M.raw h) N.reverse (M.mark φ) σ (M.far G α' ρ η κ κ) M.q =
      ∑ b, M.raw h b * mass M.graph (Pi.single b 1) N.reverse (M.lateral G α' ρ η κ φ σ) M.q :=
    mass_start M.graph (Φ := M.lateral G α' ρ η κ φ σ) (M.raw h)
  rw [hpart,turn,turn,turn,mul_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hW := measurable_gap (M.measurable_watch Ψ b) α
  have hw := weigh_compare M.graph (σ := Pi.single b 1) (l := N.reverse) (q := M.q)
    (φ₁ := M.light σ κ s K φ) (τ₁ := σ) (φ₂ := fun _ => 0) (τ₂ := σ) (φ₃ := M.mark φ)
    (τ₃ := M.spot κ) (χ := M.spot φ) (ε := C*K) (B := M.far G α' ρ η κ κ) M.nonneg hW
    fun r u y hr hq hy => by
      rw [zero_mul,zero_add]
      exact hn r u y hr hq hy
  have hz : mass M.graph (Pi.single b 1) N.reverse (fun u r => gap (M.watch Ψ b r) α *
      ∑ y, (0:ℝ≥0∞) * beat M.graph σ u y r) M.q = 0 := by
    simp only [zero_mul,Finset.sum_const_zero,mul_zero]
    have := mass_scale M.graph (σ := Pi.single b 1) (l := N.reverse) (q := M.q)
      (Φ := fun _ _ => 0) (fun _ => measurable_const) 0
    simpa only [zero_mul] using this
  rw [hz,zero_add] at hw
  have hlat (u : M.I) := M.measurable_lateral (G := G) (α := α') (ρ := ρ) (η := η) κ φ σ u
  have hbad : mass M.graph (Pi.single b 1) N.reverse (fun u r => gap (M.watch Ψ b r) α *
      ∑ y, (M.far G α' ρ η κ κ r).indicator
        (fun y => M.light σ κ s K φ y * beat M.graph σ u y r) y) M.q ≤
      mass M.graph (Pi.single b 1) N.reverse
        (fun u r => M.watch Ψ b r * M.lateral G α' ρ η κ φ σ u r) M.q +
      α * mass M.graph (Pi.single b 1) N.reverse (M.lateral G α' ρ η κ φ σ) M.q := by
    have hwl (u : M.I) : Measurable fun r => M.watch Ψ b r * M.lateral G α' ρ η κ φ σ u r :=
      (M.measurable_watch Ψ b).mul (hlat u)
    rw [← mass_scale _ hlat,← mass_add _ hwl]
    refine mass_mono _ M.nonneg fun u r _ _ => ?_
    rw [← add_mul]
    refine mul_le_mul' (gap_le _ _) (Finset.sum_le_sum fun y _ => ?_)
    exact Set.indicator_le_indicator (mul_le_mul_left (M.light_le φ y) _)
  rw [pre_beat _ M.nonneg,pre_beat _ M.nonneg,pre_leg _ M.nonneg]
  calc _ ≤ M.raw h b * _ := mul_le_mul_right (hw.trans (add_le_add_right hbad _)) _
    _ = _ := by ring

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
