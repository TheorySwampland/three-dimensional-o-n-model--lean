module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Panel
import Mathlib.Tactic.Abel

/-! A finite posterior is precisely the localization of the actual Hilbert-space posterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Reference Meet.Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : Letters A} {b : ℕ} {K : Channel b A} {S V : Finset Site}

theorem project (hq : ∀ S x, 0 < entries q S x) (hp : ∀ S x, 0 < entries p S x)
    (hk : K.push q = p) (h : S ⊆ V) (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ) :
    (Hilbert.tests p).expand S (Variation.predict hq h hK f) =
      (Hilbert.sample p hp).localize S
        (Reverse.posterior (Hilbert.sample q hq) hk ((Hilbert.tests q).expand S f)) := by
  rw [Sample.localize_apply, Sample.projection, (Hilbert.tests q).expand_refine h f]
  congr 1
  funext y
  exact Meet.Taylor.actual_report (Hilbert.sample q hq) hk hK y (f ∘ Meet.Reading.project h)

theorem project_le (hq : ∀ S x, 0 < entries q S x) (hp : ∀ S x, 0 < entries p S x)
    (hk : K.push q = p) (h : S ⊆ V) (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ)
    (G : Hilbert q) :
    ‖Reverse.posterior (Hilbert.sample q hq) hk G -
        (Hilbert.tests p).expand S (Variation.predict hq h hK f)‖ ≤
      ‖G - (Hilbert.tests q).expand S f‖ +
        ‖Reverse.posterior (Hilbert.sample q hq) hk G -
          (Hilbert.sample p hp).localize S (Reverse.posterior (Hilbert.sample q hq) hk G)‖ := by
  rw [project hq hp hk h hK f]
  let T := Reverse.posterior (Hilbert.sample q hq) hk
  let P := (Hilbert.sample p hp).localize S
  let F := (Hilbert.tests q).expand S f
  have hT (z : Hilbert q) : ‖T z‖ ≤ ‖z‖ := Reverse.norm (Hilbert.sample q hq) hk z
  have hP (z : Hilbert p) : ‖P z‖ ≤ ‖z‖ := (Hilbert.sample p hp).localize_norm S z
  change ‖T G - P (T F)‖ ≤ ‖G - F‖ + ‖T G - P (T G)‖
  calc
    _ = ‖P (T (G - F)) + (T G - P (T G))‖ := by
      rw [map_sub, map_sub]
      congr 1
      abel
    _ ≤ ‖P (T (G - F))‖ + ‖T G - P (T G)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((hP _).trans (hT _)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
