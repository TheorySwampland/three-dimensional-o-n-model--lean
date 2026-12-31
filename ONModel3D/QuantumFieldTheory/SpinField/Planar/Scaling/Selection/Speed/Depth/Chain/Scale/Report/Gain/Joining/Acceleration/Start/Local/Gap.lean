module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope

/-! Append a whole family at a nearby existing scale, keeping the coefficient of the old gap integral equal to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)

variable {v : Flow.Family} {y : Point 2} {a : Spacing}

theorem append (i : Fin w.1) {δ σ : ℝ} (hi : ∀ j, radius (centers v j - centers w i) ≤ δ)
    (hs : radii w i ≤ δ) (hσ : 0 < σ) (hσ' : ∀ j, σ ≤ radii v j)
    (hσδ : σ ≤ δ) (hδ : δ ≤ 2) :
    gaps (Flow.join w v).2 2 ≤ gaps w.2 2 +
      (v.1:ℝ) * (unitVolume * (Real.log (δ/σ) + 3)) := by
  have ha := omega_append (z := centers w) (s := radii w)
    (z' := centers v) (s' := radii v) (radii_pos w) i hi hs hσ hσ' hσδ hδ
  rw [Fintype.card_fin] at ha
  refine le_trans ?_ ha
  have he : ∀ j, 0 < Sum.elim (radii w) (radii v) j := Sum.rec (radii_pos _) (radii_pos _)
  refine omega_dom (z := centers (Flow.join w v)) (s := radii (Flow.join w v))
    (z' := Sum.elim (centers w) (centers v)) ?_ (radii_pos _) he 2
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨.inl j,?_⟩
    simp only [centers,radii,Flow.join,Sum.elim_inl,Fin.append_left,le_refl,and_self]
  | right j =>
    refine ⟨.inr j,?_⟩
    simp only [centers,radii,Flow.join,Sum.elim_inr,Fin.append_right,le_refl,and_self]

def anchor (y : Point 2) (a : Spacing) : Flow.Family :=
  ⟨1,fun _ => .inl (y,a,0)⟩

theorem single_gap (y : Point 2) (ha : a.val ≤ 2) :
    gaps (anchor y a).2 2 ≤ unitVolume * Real.log (2/a.val) := by
  rw [← omega_single y a.property ha]
  exact omega_dom (z := fun _ : Fin 1 => y) (s := fun _ : Fin 1 => a.val)
    (z' := fun _ : Unit => y) (s' := fun _ : Unit => a.val)
    (fun _ => ⟨(),rfl,le_rfl⟩) (fun _ => a.property) (fun _ => a.property) 2

theorem anchor_gap (hb : b ≤ 2) (ha : a.val ≤ cap b w (center y)) :
    gaps (Flow.join w (anchor y a)).2 2 ≤ gaps w.2 2 +
      unitVolume * (Real.log (2/b) + Real.log (cap b w (center y) / a.val) + 3) := by
  have hp := a.property.trans_le ha
  have he := cap_le b w (center y)
  have hb₀ := hp.trans_le he
  have hlog := Real.log_nonneg ((one_le_div hb₀).mpr hb)
  have hv := unitVolume_pos.le
  rcases he.eq_or_lt with h|h
  · refine (Slot.gaps_join _ _ _).trans (add_le_add le_rfl
      ((single_gap y (ha.trans (he.trans hb))).trans (mul_le_mul_of_nonneg_left ?_ hv)))
    rw [h,Real.log_div (by norm_num) hb₀.ne',Real.log_div hb₀.ne' a.property.ne',
      Real.log_div (by norm_num) a.property.ne']
    linarith
  obtain ⟨i,hi⟩ := cap_witness h
  rw [dist_center] at hi
  have h₁ := (le_max_left _ _).trans_eq hi
  have h₂ := (le_max_right _ _).trans_eq hi
  refine (append (v := anchor y a) i (fun _ => h₁) h₂ a.property
    (fun _ => le_rfl) ha (he.trans hb)).trans (add_le_add le_rfl ?_)
  change ((1:ℕ):ℝ) * _ ≤ _
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) hv

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
