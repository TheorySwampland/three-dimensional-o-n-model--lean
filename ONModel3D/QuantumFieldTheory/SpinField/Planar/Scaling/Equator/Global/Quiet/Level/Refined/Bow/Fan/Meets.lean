module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Unions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The corresponding sweep by intersections. The nearer
point of the diameter now belongs to the endpoint circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Real

variable {θ d b u h C : ℝ} {x : ℂ} {z : ℝ × ℝ}

theorem lower_add : x ∈ lower z d b (b+u) ↔ ∀ v ∈ Icc 0 u, x ∈ cap z d (b+v) := by
  constructor
  · exact fun hx _ hv => hx _ (add_mem hv)
  intro hx v hv
  simpa only [show b+(v-b) = v by ring] using
    hx (v-b) ⟨sub_nonneg.mpr hv.1,by linarith only [hv.2]⟩

theorem lower_sub : x ∈ lower z d (b-u) b ↔ ∀ v ∈ Icc 0 u, x ∈ cap z d (b-v) := by
  constructor
  · exact fun hx _ hv => hx _ (sub_mem hv)
  intro hx v hv
  simpa only [sub_sub_cancel] using hx (b-v) ⟨sub_nonneg.mpr hv.2,by linarith only [hv.1]⟩

theorem Scene.intersection (e : Scene θ d u h) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C h (fun r => lower (θ,r) d b (b+u))
      (fun r => lower (θ,r) d (b-u) b) (concaveChart θ d b u) := by
  have hw : Steps u (Icc 0 u) :=
    ⟨left_mem_Icc.mpr e.angle.1.le,right_mem_Icc.mpr e.angle.1.le,Subset.rfl⟩
  refine sweep e.base e.turn e.positive hc (e.inner_guide b) ?_ ?_ ?_ ?_
  · refine e.inner (f := fun P => ∀ v ∈ Icc 0 u, P (b+v))
      (lower_sheet e.base e.turn (le_add_of_nonneg_right e.angle.1.le)) ?_
      (fun _ _ _ => lower_add) ?_ ?_
    · intro P Q H G v hv
      exact H _ (band_add b hw hv) (G v hv)
    · exact fun P H => ⟨by simpa using H 0 hw.left,.inr (H u hw.right)⟩
    exact fun _ H _ hv => H _ (band_add b hw hv)
  · refine e.inner (f := fun P => ∀ v ∈ Icc 0 u, P (b-v))
      (lower_sheet e.base e.turn (sub_le_self _ e.angle.1.le)) ?_
      (fun _ _ _ => lower_sub) ?_ ?_
    · intro P Q H G v hv
      exact H _ (band_sub b hw hv) (G v hv)
    · exact fun P H => ⟨by simpa using H 0 hw.left,.inl (H u hw.right)⟩
    exact fun _ H _ hv => H _ (band_sub b hw hv)
  · rintro r hr x ⟨hp,hn⟩
    rw [lower_sub] at hn
    push Not at hn
    obtain ⟨v,hv,hv'⟩ := hn
    exact (e.inner_side hr b x).mpr (compare (e.view hr)
      ⟨hv.1,hv.2.trans e.angle.2⟩ (lower_add.mp hp v hv) hv')
  rintro r hr x ⟨hp,hn⟩ hm
  rw [lower_add] at hn
  push Not at hn
  obtain ⟨v,hv,hv'⟩ := hn
  exact (compare_neg (e.view hr) ⟨hv.1,hv.2.trans e.angle.2⟩
    (lower_sub.mp hp v hv) hv').not_gt ((e.inner_side hr b x).mp hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
