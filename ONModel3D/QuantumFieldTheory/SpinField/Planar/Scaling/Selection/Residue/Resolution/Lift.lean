module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Center
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The real principalization also covers nonstationary visits.
Extract one chart over the limiting fiber point, retaining the
original mesh indices, including their successors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Set
open scoped Topology

variable {J ι X H : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {h : X → H}
    {C : Reference.Cover J ι h}

/-- In addition to the stationary cover, the same compact boxes
cover a neighborhood. The real unit is needed only as a germ at
points mapping to zero. -/
structure Resolution (C : Reference.Cover J ι h) where
  full : ∀ᶠ x in 𝓝 0, ∃ j, x ∈ C.π j '' C.box j
  exponent : J → ι →₀ ℕ
  factor : ∀ j, ∀ a ∈ C.box j, C.π j a = 0 → Factored (h ∘ C.π j) (exponent j) a

namespace Resolution

variable [Fintype J] (D : Resolution C)

def degree : ℕ := Finset.univ.sup fun j => (D.exponent j).degree

/-- Lifts of a subsequence converge to a point of a single box.
The lifted coordinate is a function of the original index, even
when the visiting sequence is not injective. -/
theorem lift {x : ℕ → X} {σ : ℕ → ℕ} (h₀ : h 0 = 0)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∃ (π : (ι → ℝ) → X) (α : ι →₀ ℕ) (y : ℕ → ι → ℝ),
        AnalyticAt ℝ π 0 ∧ π 0 = 0 ∧ α ≠ 0 ∧ α.degree ≤ D.degree ∧
        Factored (h ∘ π) α 0 ∧ Tendsto y (map (σ ∘ τ) atTop) (𝓝 0) ∧
        ∀ᶠ n in map (σ ∘ τ) atTop, π (y n) = x n := by
  obtain ⟨j, hj⟩ := frequently_exists.mp (hx.eventually D.full).frequently
  obtain ⟨ρ, hρ, hmem⟩ := exists_seq_forall_of_frequently hj
  let u (n : ℕ) := Function.invFunOn (C.π j) (C.box j) (x n)
  have hu (m : ℕ) : u (σ (ρ m)) ∈ C.box j ∧ C.π j (u (σ (ρ m))) = x (σ (ρ m)) :=
    Function.invFunOn_pos (hmem m)
  obtain ⟨a, ha, θ, hθ, ht⟩ := (C.compact j).tendsto_subseq
    (x := fun m => u (σ (ρ m))) fun m => (hu m).1
  let τ := ρ ∘ θ
  have hτ : Tendsto τ atTop atTop := hρ.comp hθ.tendsto_atTop
  have he : C.π j a = 0 := by
    have hp := (C.analytic j a ha).continuousAt.tendsto.comp ht
    apply tendsto_nhds_unique hp
    exact (hx.comp hτ).congr fun m => (hu (θ m)).2.symm
  obtain ⟨α, hα, hd, hf⟩ := (D.factor j a ha he).centered
    (by rw [Function.comp_apply, he, h₀])
  refine ⟨τ, hτ, fun z => C.π j (a+z), α, fun n => u n - a,
    (C.analytic j a ha).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _),
    by simpa only [add_zero] using he, hα, hd.trans (Finset.le_sup (f := fun j => (D.exponent j).degree)
      (Finset.mem_univ j)), hf, ?_, ?_⟩
  · apply tendsto_map'_iff.mpr
    have hc := ht.sub_const a
    rw [sub_self] at hc
    exact hc
  apply eventually_map.mpr
  exact Eventually.of_forall fun n => by
    simp only [add_sub_cancel]
    exact (hu (θ n)).2

end Resolution
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
