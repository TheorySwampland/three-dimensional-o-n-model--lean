module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled

/-! Vary one width of a sheet and read a discrete family of unweighted scalar entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Filter
open scoped Topology

variable {κ : Type} {F : Frame κ} (o : F.Tables) (η : Wide)

theorem put_analytic (x : Table.Map F.Tone) : AnalyticAt ℝ (F.put o η.width) x :=
  analyticAt_const.add (((F.inject η.width).analyticAt _).comp
    (analyticAt_id.sub analyticAt_const))

theorem put_limit : Tendsto (F.put o η.width) (𝓝 (F.slice o η.width)) (𝓝 o) := by
  have h := (put_analytic o η (F.slice o η.width)).continuousAt.tendsto
  rwa [F.put_slice] at h

variable {o}

theorem sampled_entry {A : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (S : F.Quantity o A) (hs : S.weight = Weight.one) :
    ∀ᶠ x in 𝓝 (F.slice o η.width), ∀ i, S.sampled η (F.put o η.width x) i =
      S.form (value F.cost F.period_pos (F.put o η.width x) η.width) i := by
  filter_upwards [(put_limit o η).eventually S.eval] with x hx i
  have he := hx η i
  rw [hs,Weight.one_level,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
