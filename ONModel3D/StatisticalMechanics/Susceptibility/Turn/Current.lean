module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Reflection

/-! A layer reads an arbitrary real combination of the currents along
coordinate zero. Reflection in time sends that combination to the same
combination in the other layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang
open PhaseDiagram.Threshold (Side Cube project project_step)
open FixedCenter.Large.Spectrum (Mirror)
open FixedCenter.Large.Spectrum renaming step → jump
open Susceptibility.Torus (frame)

variable {N : ℕ+} {D : ℝ} {L : Side}
  (G : Torus.Data N D) (f : ZMod L.val → ℝ) (p q : Fin N)
  (b : ZMod L.val → ZMod L.val → ℝ)
  {s t : ZMod L.val} {R : Mirror (project L) 2}

/-- Weighted current in one time layer. -/
def layer (s : ZMod L.val) (σ : Cube L → Spin N) : ℝ :=
  ∑ x : Cube L with x 2 = s, b (x 0) (x 1) * current (frame G L) p q (x,0) σ

theorem continuous_layer (s : ZMod L.val) :
    Continuous (layer (L := L) G p q b s) :=
  continuous_finsetSum _ fun x _ => (continuous_current (frame G L) p q (x,0)).const_mul _

theorem dependsOn_layer (h : Across s t R) : DependsOn (layer (L := L) G p q b s) R.half := by
  intro σ η he
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := (Finset.mem_filter.mp hx).2
  have hy : (x + jump (project L) 0) 2 = s := by simp [jump, project_step, hx']
  change _ * (G.β * ((σ x).val p * (σ (x + jump (project L) 0)).val q -
    (σ x).val q * (σ (x + jump (project L) 0)).val p)) = _
  rw [he _ (h.half _ hx'), he _ (h.half _ hy)]
  rfl

theorem current_reflect (R : Mirror (project L) 2) (x : Cube L) (σ : Cube L → Spin N) :
    current (frame G L) p q (x,0) (σ ∘ R.map) =
      current (frame G L) p q (R.map x,0) σ := by
  change G.β * ((σ (R.map x)).val p * (σ (R.map (x + jump (project L) 0))).val q -
    (σ (R.map x)).val q * (σ (R.map (x + jump (project L) 0))).val p) = _
  rw [R.lateral _ _ (by decide)]
  rfl

theorem layer_reflect (h : Across s t R) (σ : Cube L → Spin N) :
    layer G p q b s (σ ∘ R.map) = layer G p q b t σ := by
  refine Finset.sum_equiv R.equiv ?_ fun x _ => ?_
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      FixedCenter.Large.Spectrum.Mirror.equiv_apply, h.time]
    rw [sub_eq_iff_eq_add, add_comm s t, add_right_inj, eq_comm]
  · simp only [FixedCenter.Large.Spectrum.Mirror.equiv_apply, h.first, h.second, current_reflect]

/-- The two layers need not be separated. -/
theorem layer_nonneg (s t : ZMod L.val) :
    0 ≤ mean ((frame G L).action (fun x => f (x 0)))
      (fun σ => layer G p q b s σ * layer G p q b t σ) := by
  obtain ⟨R, h⟩ := exists_across L s t
  have hp := mean_reflect_nonneg G f h (continuous_layer G p q b s) (dependsOn_layer G p q b h)
  simpa only [layer_reflect G p q b h] using hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
