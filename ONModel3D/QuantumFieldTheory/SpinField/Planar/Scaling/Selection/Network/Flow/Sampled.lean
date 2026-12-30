module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solve

/-! A countable list of unweighted readings at one width. On its analytic
domain no entry is lost on passing to a bounded table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

theorem bounded_finite {I : Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (f : I → ℝ) (i : I) : bounded f i = f i :=
  bounded_apply ⟨∑ j, ‖f j‖,fun j => Finset.single_le_sum
    (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩ i

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {V : Family → ℝ}
    {I : Type*} [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (S : Symbol C hb o I)

/-- The map at a single width of a countable table of quantities. -/
def sampled (u : Wide) (T : Sheet A B b) : Table.Map I :=
  separate (S.map T) u

theorem analytic_sampled (u : Wide) : AnalyticAt ℝ (S.sampled u) o :=
  ((Fam.eval u).analyticAt _).comp (((separate (I := I)).analyticAt _).comp S.analytic)

theorem sampled_eq (hS : S.weight = Weight.one) :
    ∀ᶠ T in 𝓝 o, ∀ u : Wide, S.sampled u T = bounded (S.form (value C hb T u.width)) := by
  filter_upwards [S.eval] with T hT u
  refine (bounded_table (S.sampled u T)).symm.trans (congrArg bounded (funext fun i => ?_))
  have h := hT u i
  rw [hS,Weight.one_level,mul_one] at h
  exact h

theorem sampled_base (hS : S.weight = Weight.one) (hV : Steady C hb o V) (u : Wide) :
    S.sampled u o = bounded (S.form V) := by
  rw [(S.sampled_eq hS).self_of_nhds u,hV u]

theorem bounded_form (hS : S.weight = Weight.one) (hV : Steady C hb o V) (i : I) :
    bounded (S.form V) i = S.form V i := by
  let u : Wide := ⟨0,le_rfl,zero_le_one⟩
  rw [← S.sampled_base hS hV u]
  have h := S.eval.self_of_nhds u i
  rw [hS,Weight.one_level,mul_one,hV u] at h
  exact h

end Symbol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
