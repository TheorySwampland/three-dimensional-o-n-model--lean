module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Rate

/-! The moving whole-box moment theorem controls every initial private kernel uniformly over all admissible depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

open Critical Reference
open Magnetic.Word.Survey (Broad privateLaw sparseCost)
open Magnetic.Actual.Integrability (Whole)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {q : ℕ → ℤ → Letters A}

theorem broad (hp : ∀ s i S y, 0 < entries (q s i) S y)
    (hu : ∀ s i S, Profile.base ∘ Profile.test (S := S) U s i = Meet.Mixing.mean (q s i) S)
    (h : ∀ L ≤ l, ∀ a : ℕ → ℝ, Meet.PositiveScale L a →
      Meet.window a =O[L] (fun s => (T s:ℝ)) → Whole L a T q U) :
    Broad l T U := by
  intro k p B
  have hv : Varies l T (Bounds U k p B) := by
    intro L hL j hj ht
    obtain ⟨C,hC,he⟩ := whole hj ht (h L hL _ (positive hj) (short hj ht)) k p B
    obtain ⟨D,hD⟩ := payment k p hC
    refine ⟨D,?_⟩
    filter_upwards [he,hj.eventually_ge_atTop 1,(positive hj).large]
      with s hs hi hw x hx S hS I _ P hP
    have hr : Reads (entries (q s (-(j s:ℤ))) S) U s (-(j s:ℤ)) := fun f =>
      congrFun (hu s _ S) f
    have h₁ := one_le_exp_iff.mpr (mul_nonneg hC.le (zero_le_one.trans hw))
    have h₂ := cost hr (hp _ _ _) (Meet.Reading.total ..) h₁ hP (hs S hS x hx)
    rw [window_eq] at h₂
    exact h₂.trans (hD _ hi)
  obtain ⟨D,hD⟩ := uniform (monotone U k p B) hv
  exact ⟨D+1,by positivity,D,hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
