module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Split
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.Tactic.Ring

/-! Cutting a finite section into two pieces, ising-ii/lateral.md,
lines 46–55, and os/vector/surface.md, lines 44–52. Only the layer
energies change, since the interlayer kernel factors exactly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism Prism.Spectrum PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal internal_mono)

variable {N : ℕ+} {S B J : Finset Site} {β : ℝ}

private theorem energy_cut (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J) (σ : SpinConfiguration N) :
    |energy N (internalBonds B) σ -
      (energy N (internalBonds S) σ + energy N (internalBonds (B \ S)) σ)| ≤ 6 * J.card := by
  let D := internalBonds S ∪ internalBonds (B \ S)
  have hd : Disjoint (internalBonds S) (internalBonds (B \ S)) :=
    Finset.disjoint_left.mpr fun _ he hf =>
      (Finset.mem_sdiff.mp (mem_internal.mp hf).1).2 (mem_internal.mp he).1
  have hs : D ⊆ internalBonds B :=
    Finset.union_subset (internal_mono h) (internal_mono Finset.sdiff_subset)
  have hw : internalBonds B \ D ⊆ incidentBonds J := by
    intro e he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hx, hy⟩ := mem_internal.mp he
    apply mem_incident.mpr
    by_cases h₁ : e.1 ∈ S
    · have h₂ : target e ∉ S := fun h₂ =>
        hn (Finset.mem_union_left _ (mem_internal.mpr ⟨h₁, h₂⟩))
      exact .inr (hJ _ (endpoints_mem (mem_incident.mpr (.inl h₁))).2 hy h₂)
    · have h₂ : target e ∈ S := by
        by_contra hn'
        exact hn (Finset.mem_union_right _ (mem_internal.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hx, h₁⟩, Finset.mem_sdiff.mpr ⟨hy, hn'⟩⟩))
      exact .inl (hJ _ (endpoints_mem (mem_incident.mpr (.inr h₂))).1 hx h₁)
  have he : energy N (internalBonds B) σ -
      (energy N (internalBonds S) σ + energy N (internalBonds (B \ S)) σ) =
      energy N (internalBonds B \ D) σ := by
    simp only [energy_apply, Finset.sum_sdiff_eq_sub hs, D, Finset.sum_union hd]
  rw [he]
  refine (abs_energy_le _ _).trans ?_
  exact_mod_cast (Finset.card_le_card hw).trans (XY.Current.Label.card_incident_le J)

theorem log_endWeight_cut (β : ℝ) (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J) (x : Pattern N B) :
    |Real.log (endWeight N B β x) - (Real.log (endWeight N S β (cut h x)) +
      Real.log (endWeight N (B \ S) β (cut Finset.sdiff_subset x)))| ≤
      3 * |β| * J.card := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let σ := fillRegion B (fun _ => s) x
  have he {D : Finset Site} (hd : D ⊆ B) :
      Real.log (endWeight N D β (cut hd x)) = β / 2 * energy N (internalBonds D) σ := by
    have hx : cut hd x = fun i : ↥D => σ i.val := by
      funext i
      simp only [σ, cut_apply, fillRegion, dite_eq_left (hd i.property)]
    change Real.log (Real.sqrt (weight β D 0 (cut hd x))) = _
    rw [Real.log_sqrt (show 0 ≤ weight β D 0 (cut hd x) from (Real.exp_pos _).le), hx]
    change Real.log (freeWeight β D σ) / 2 = _
    rw [freeWeight_eq_exp, Real.log_exp]
    ring
  have hb : Real.log (endWeight N B β x) = β / 2 * energy N (internalBonds B) σ :=
    he (Finset.Subset.refl B)
  rw [hb, he h, he Finset.sdiff_subset, ← mul_add, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (energy_cut h hJ σ) (abs_nonneg _)).trans_eq ?_
  rw [abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  ring

private theorem log_spin (hβ : 0 ≤ β) (x y : Pattern N B) :
    Real.log ((spin N B hβ).T x y) =
      Real.log (endWeight N B β x) + Real.log (kernel N B β x y) +
      Real.log (endWeight N B β y) := by
  rw [spin_T, Real.log_mul (mul_pos (endWeight_pos _ _) (kernel_pos _ _ _)).ne'
    (endWeight_pos _ _).ne', Real.log_mul (endWeight_pos _ _).ne' (kernel_pos _ _ _).ne']

theorem log_transfer_cut (hβ : 0 ≤ β) (h : S ⊆ B)
    (hJ : ∀ x ∈ neighborhood S, x ∈ B → x ∉ S → x ∈ J) (x y : Pattern N B) :
    |Real.log ((spin N B hβ).T x y) -
      (Real.log ((spin N S hβ).T (cut h x) (cut h y)) +
        Real.log ((spin N (B \ S) hβ).T (cut Finset.sdiff_subset x)
          (cut Finset.sdiff_subset y)))| ≤ 6 * |β| * J.card := by
  rw [log_spin, log_spin, log_spin, kernel_split h,
    Real.log_mul (kernel_pos _ _ _).ne' (kernel_pos _ _ _).ne',
    show 6 * |β| * J.card = 3 * |β| * J.card + 3 * |β| * J.card by ring]
  refine le_trans ?_ (add_le_add (log_endWeight_cut β h hJ x) (log_endWeight_cut β h hJ y))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
