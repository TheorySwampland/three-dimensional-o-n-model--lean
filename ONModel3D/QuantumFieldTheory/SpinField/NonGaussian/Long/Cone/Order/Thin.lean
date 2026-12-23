module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Linear

/-! Scaling of the terminal weight, and the marked time on small sets which are fixed before the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ σ' τ τ' φ : I → ℝ≥0∞} {q : I → ℝ} {l : List (I → ℝ≥0∞)} {Φ : I → Reading I} {C : ℝ≥0∞}
  {B : (I → ℝ) → Set I}

omit [DecidableEq I] in
theorem leg_scale (h : ∀ y, τ' y ≤ C * τ y) (u : I) (r : I → ℝ) : leg g τ' u r ≤ C * leg g τ u r := by
  rw [leg,leg,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => (mul_le_mul_left (h b) _).trans_eq (mul_assoc ..)

omit [DecidableEq I] in
theorem beat_scale (h : ∀ y, τ' y ≤ C * τ y) (u y : I) (r : I → ℝ) :
    beat g τ' u y r ≤ C * beat g τ u y r := by
  rw [beat,beat,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => (mul_le_mul_left (h b) _).trans_eq (mul_assoc ..)

theorem load_scale (hq : 0 ≤ q) (h : ∀ y, τ' y ≤ C * τ y) : load g σ l τ' q ≤ C * load g σ l τ q := by
  rw [load,load,← mass_scale g (measurable_leg g τ)]
  exact mass_mono g hq fun u r _ _ => leg_scale g h u r

theorem part_scale (hq : 0 ≤ q) (hB : Seen B) (h : ∀ y, τ' y ≤ C * τ y) :
    part g σ l φ τ' B q ≤ C * part g σ l φ τ B q := by
  rw [part,part,← mass_scale g (measurable_part g hB φ τ)]
  refine mass_mono g hq fun u r _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ B r
  · simp only [Set.indicator_of_mem hy]
    exact (mul_le_mul_right (beat_scale g h u y r) _).trans_eq (mul_left_comm ..)
  · simp only [Set.indicator_of_notMem hy,mul_zero,le_refl]

theorem mass_nil (σ : I → ℝ≥0∞) (Φ : I → Reading I) (q : I → ℝ) :
    mass g σ [] Φ q = ∑ a, σ a * Φ a q := by
  rw [mass,start,walk_nil,ENNReal.div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm,mul_comm (Φ a q),← mul_assoc (Z g q)⁻¹,
    ENNReal.inv_mul_cancel (Z_pos g q).ne' (Z_top g q),one_mul]

/-- A part on a fixed set is a load with the restricted mark. -/
theorem part_fixed (hq : 0 ≤ q) (S : Set I) :
    part g σ l φ τ (fun _ => S) q = load g σ (l ++ [S.indicator φ]) τ q := by
  rw [load_append g hq,part]
  refine congrArg (fun Φ => mass g σ l Φ q) (funext fun u => funext fun r => ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem hy,zero_mul]
end

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {f : Space → ℝ} {ρ : ℝ}
  {l : List (Space → ℝ)} {σ : ∀ i, (M i).I → ℝ≥0∞}

/-- The readings from a start weight are bounded. -/
theorem Start.bounded (hσ : Start 𝒰 M ρ σ) (l : List (Space → ℝ)) (f : Space → ℝ)
    (hl : Windows l ρ) (hf : Window f ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in 𝒰, (M i).read (σ i) l f ≤ C := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.ahead f hf
  obtain ⟨C,hC,hc⟩ := hτ.bounded l hl
  exact ⟨D*C,ENNReal.mul_ne_top hD hC,hc.mono fun i hi =>
    (load_scale _ (M i).nonneg (hd i)).trans (mul_le_mul_right hi _)⟩

/-- A small set fixed before the path carries little time at the last mark before a window. -/
theorem Start.fixed_ahead (hσ : Start 𝒰 M ρ σ) (hl : Windows l ρ) {φ : Space → ℝ} (hφ : Window φ ρ)
    (hf : Window f ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ i in 𝒰, ∀ T : Set (M i).I,
      (∀ y ∈ T, ‖(M i).place y‖ ≤ ρ) → (M i).size T ≤ δ → load (M i).graph (σ i)
        (l.map (M i).mark ++ [T.indicator ((M i).mark φ)]) ((M i).raw f) (M i).q ≤ ε := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.ahead f hf
  have hD' : D + 1 ≠ ⊤ := by simp [hD]
  obtain ⟨δ,hδ,h⟩ := hτ.fixed l φ hl hφ (ε/(D+1)) (ENNReal.div_ne_zero.mpr ⟨hε,hD'⟩)
  refine ⟨δ,hδ,h.mono fun i hi T hT hs => (load_scale _ (M i).nonneg (hd i)).trans
    ((mul_le_mul' le_self_add (hi T hT hs)).trans (ENNReal.mul_div_cancel (by simp) hD').le)⟩

/-- The same on the way back to the start weight. -/
theorem Start.fixed_behind (hσ : Start 𝒰 M ρ σ) (hl : Windows l ρ) {φ : Space → ℝ}
    (hφ : Window φ ρ) (hf : Window f ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ i in 𝒰, ∀ T : Set (M i).I,
      (∀ y ∈ T, ‖(M i).place y‖ ≤ ρ) → (M i).size T ≤ δ → load (M i).graph ((M i).raw f)
        (l.map (M i).mark ++ [T.indicator ((M i).mark φ)]) (σ i) (M i).q ≤ ε := by
  obtain ⟨τ,hτ,D,hD,hd⟩ := hσ.behind f hf
  have hD' : D + 1 ≠ ⊤ := by simp [hD]
  obtain ⟨δ,hδ,h⟩ := hτ.fixed l φ hl hφ (ε/(D+1)) (ENNReal.div_ne_zero.mpr ⟨hε,hD'⟩)
  refine ⟨δ,hδ,h.mono fun i hi T hT hs => (load_scale _ (M i).nonneg (hd i)).trans
    ((mul_le_mul' le_self_add (hi T hT hs)).trans (ENNReal.mul_div_cancel (by simp) hD').le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
