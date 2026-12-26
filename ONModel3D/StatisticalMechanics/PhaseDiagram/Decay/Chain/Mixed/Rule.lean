module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Collect

/-! The pointwise contraction on a numbered row. The one-dimensional
separation is used only for the two slab estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {u : Space} {p : Fin n → Space} {a : Fin 3}

theorem row_radius (ha : ∀ k l, k ≠ l → p k a ≠ p l a) (hu : ∀ k, u a ≠ p k a) :
    ∃ r : ℝ, 0 < r ∧ (∀ k l, k ≠ l → 4 * r < |p k a - p l a|) ∧
      ∀ k, 4 * r < |u a - p k a| := by
  obtain ⟨d,hd,h1⟩ := exists_lower (fun z : Fin n × Fin n => |p z.1 a - p z.2 a|)
    (fun z => z.1 ≠ z.2) (fun z h => abs_pos.mpr (sub_ne_zero.mpr (ha _ _ h)))
  obtain ⟨e,he,h2⟩ := exists_lower (fun k => |u a - p k a|) (fun _ => True)
    (fun k _ => abs_pos.mpr (sub_ne_zero.mpr (hu k)))
  refine ⟨min d e / 8,by positivity,fun k l hkl => ?_,fun k => ?_⟩
  · have h3 : d ≤ |p k a - p l a| := h1 (k,l) hkl
    linarith [min_le_left d e]
  · linarith [h2 k trivial,min_le_right d e]

/-- The contraction result at sites with no test windows. -/
def Rule (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin N → ℝ) (u : Space) (b : Fin n → Bool)
    (g : Fin n → Fin N → ℝ) (p : Fin n → Space) :=
  Tendsto (fun R => mean i j ν R (leg f (corner R u) :: position b g p R) -
    collection i j ν R f u b g p) atTop (𝓝 0)

theorem Context.row_rule (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1) (hg : Admissible i g (doubles b))
    (ha : ∀ k l, k ≠ l → p k a ≠ p l a) (hu : ∀ k, u a ≠ p k a)
    (he : ∀ r : ℝ, 0 < r → (∀ k l, k ≠ l → 4 * r < ‖p k - p l‖) →
      (∀ k, 4 * r < ‖u - p k‖) → Errors i j ν f (position b g p) p u r) :
    Rule i j ν f u b g p := by
  obtain ⟨r,hr,h1,h2⟩ := row_radius ha hu
  obtain ⟨L,hL⟩ := exists_nat_gt (‖p‖ + 41 * r)
  have hin : Function.Injective p := by
    intro k l h
    by_contra hkl
    exact ha k l hkl (by rw [h])
  have h3 (k l) (hkl : k ≠ l) : 4 * r < ‖p k - p l‖ := (h1 k l hkl).trans_le
    (Tensor.abs_apply_le (p k - p l) a)
  have h4 (k) : 4 * r < ‖u - p k‖ := (h2 k).trans_le (Tensor.abs_apply_le (u - p k) a)
  have ht := (H.expand hf (position_table hg hin) (he r hr h3 h4) (half_pos hr)
    (by linarith) h3 h4 h2 (fun k => by linarith [norm_le_pi_norm p k] : ∀ k, ‖p k‖ + r < L)).add
    (H.collect hf hg (half_pos hr) (a := a) (fun k l hkl => by linarith [h1 k l hkl])
      (fun k => by linarith [norm_le_pi_norm p k] : ∀ k, ‖p k‖ + 41 * (r/2) < L) u)
  rw [zero_add] at ht
  exact ht.congr fun R => by ring

theorem Context.rule_low (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1) (hg : Admissible i g (doubles b))
    (hb : (doubles b).card ≤ 2)
    (ha : ∀ k l, k ≠ l → p k a ≠ p l a) (hu : ∀ k, u a ≠ p k a) :
    Rule i j ν f u b g p :=
  H.row_rule hf hg ha hu fun _ hr hp hu => H.errors hf hg hb hr hp hu


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
