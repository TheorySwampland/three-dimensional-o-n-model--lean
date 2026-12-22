module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Projection
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Transfer a common internal direction and a subsequential limit to
the right-sided filter of positive lattice spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {z : Spacing → Spacing}
  {a : ℕ → Spacing} {μ : FieldLaw N} {e : SpinSpace N}

/-- The orthogonal identity passes to any common moment limit. Equality
with the lattice field is only needed on the tail of the selected sequence. -/
theorem limit_mixedMoment_eq_component (hs : IsSpinSymmetric ν)
    (hF : ∀ᶠ j in atTop, F (a j) = latticeField z (a j))
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) (he : ‖e‖ = 1) {n : ℕ} {f : Fin n → RealTest} {g : Fin n → SpinTest N}
    (h : ∀ j x, g j x = f j x • e) :
    mixedMoment μ g = mixedMoment μ (fun j => componentTest i (f j)) := by
  refine tendsto_nhds_unique (((hl.2 n g).2.2).congr' ?_)
    (hl.2 n (fun j => componentTest i (f j))).2.2
  filter_upwards [hF] with j hj
  rw [hj]
  exact mixedMoment_eq_component hs (isLatticeField z) (a j) i he h

/-- Strict positivity for the actual directional test follows from the
coordinate condition in the nondegeneracy statement. -/
theorem limit_variance_pos (hs : IsSpinSymmetric ν)
    (hF : ∀ᶠ j in atTop, F (a j) = latticeField z (a j))
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (he : ‖e‖ = 1) {f : RealTest} {g : SpinTest N}
    (h : ∀ x, g x = f x • e) (hf : f ≠ 0) :
    0 < ∫ ω, (ω g)^2 ∂μ.toMeasure := by
  let i : Fin N := ⟨0, N.pos⟩
  have hh := limit_mixedMoment_eq_component hs hF hl i he
    (f := fun _ : Fin 2 => f) (g := fun _ => g) (fun _ => h)
  simp only [mixedMoment, Fin.prod_const] at hh
  exact (hd.2 i f hf).trans_eq hh.symm

theorem tendsto_atBot_of_vanishing (ha : Vanishing a) : Tendsto a atTop atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  exact (ha.eventually (gt_mem_nhds b.property)).mono fun _ h => le_of_lt h

/-- The extended-real limsup keeps the complete positive-spacing filter.
Only the prescribed sequence is used to lower-bound it. -/
theorem le_limsup_spacing (ha : Vanishing a) {u : Spacing → ℝ} {r : ℝ}
    (ht : Tendsto (fun j => u (a j)) atTop (𝓝 r)) :
    (r : EReal) ≤ limsup (fun b => (u b : EReal)) atBot := by
  refine le_limsup_of_le ⟨⊤, Eventually.of_forall fun _ => le_top⟩ fun b hb => ?_
  exact le_of_tendsto (EReal.tendsto_coe.mpr ht) ((tendsto_atBot_of_vanishing ha).eventually hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
