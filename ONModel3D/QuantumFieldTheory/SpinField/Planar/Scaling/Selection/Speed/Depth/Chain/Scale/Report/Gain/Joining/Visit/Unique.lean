module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Return

/-! All coefficients, including the constant one, have a unique
limit on every nonempty subfilter of the original visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row.Returns

open Filter

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {F : ℕ → Row (Test.tests A) X} {r r' : Row (Test.tests A) X}

theorem restrict (h : Returns g F r) (hl : l ≤ g) : Returns l F r := by
  refine ⟨fun k => ?_,fun k v S x => (h.words k v S x).mono_left hl⟩
  obtain ⟨a,C,hC,hb⟩ := h.bound k
  exact ⟨a,C,hC,hb.filter_mono hl⟩

theorem unique_of_le [l.NeBot] (h : Returns g F r) (hl : l ≤ g) (h' : Returns l F r') :
    r' = r := by
  have he : r'.terms = r.terms := by
    funext k
    cases k with
    | zero => exact r'.zero.trans r.zero.symm
    | succ k =>
      apply ContinuousMultilinearMap.ext
      intro v
      exact tendsto_nhds_unique (h'.limit k v) ((h.limit k v).mono_left hl)
  cases r'
  cases r
  rw [Row.mk.injEq]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row.Returns
end
