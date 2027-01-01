module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Meets

/-! Lift the order on projections to comparisons of the
three caps and to extremal disks of a short interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Bow.Fan (along across Data)

variable {θ d r b u t : ℝ} {x : ℂ}

theorem transport (h : Data θ d r) (he : along x b ≤ along x t)
    (hx : x ∈ cap (θ,r) d b) : x ∈ cap (θ,r) d t := by
  have ha : 0 < Fan.score θ d r x b := (h.mem _).mp hx
  apply (h.mem _).mpr
  change 0 < Fan.score θ d r x t
  rw [Fan.score_eq] at ha ⊢
  exact ha.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (mul_pos two_pos h.offset_bounds.1).le))

theorem front_order (h : Data θ d r) (s : Sector (along x b) (across x b) u) :
    (x ∈ cap (θ,r) d (b+u) → x ∈ cap (θ,r) d b) ∧
    (x ∈ cap (θ,r) d (b-u) → x ∈ cap (θ,r) d b) :=
  ⟨transport h (by rw [plus_wave]; exact s.end_le),
   transport h (by rw [minus_wave]; exact s.flip.end_le)⟩

theorem back_order (h : Data θ d r) (s : Sector (-along x b) (-across x b) u) :
    (x ∈ cap (θ,r) d b → x ∈ cap (θ,r) d (b+u)) ∧
    (x ∈ cap (θ,r) d b → x ∈ cap (θ,r) d (b-u)) := by
  refine ⟨transport h ?_,transport h ?_⟩
  · rw [plus_wave,← neg_le_neg_iff,← negate]
    exact s.end_le
  rw [minus_wave,← neg_le_neg_iff,← negate]
  exact s.flip.end_le

theorem front_lower (h : Data θ d r) (s : Sector (along x b) (across x b) u)
    (hu : u ≤ π/2) :
    (x ∈ lower (θ,r) d b (b+u) ↔ x ∈ cap (θ,r) d (b+u)) ∧
    (x ∈ lower (θ,r) d (b-u) b ↔ x ∈ cap (θ,r) d (b-u)) := by
  have he := right_mem_Icc.mpr s.angle.1.le
  rw [Fan.lower_add,Fan.lower_sub]
  refine ⟨⟨fun hx => hx _ he,fun hx v hv => transport h ?_ hx⟩,
    ⟨fun hx => hx _ he,fun hx v hv => transport h ?_ hx⟩⟩
  · rw [plus_wave,plus_wave]
    exact s.least hu hv
  rw [minus_wave,minus_wave]
  exact s.flip.least hu hv

theorem back_upper (h : Data θ d r) (s : Sector (-along x b) (-across x b) u)
    (hu : u ≤ π/2) :
    (x ∈ upper (θ,r) d b (b+u) ↔ x ∈ cap (θ,r) d (b+u)) ∧
    (x ∈ upper (θ,r) d (b-u) b ↔ x ∈ cap (θ,r) d (b-u)) := by
  have he := right_mem_Icc.mpr s.angle.1.le
  rw [Fan.upper_add,Fan.upper_sub]
  refine ⟨⟨?_,fun hx => ⟨_,he,hx⟩⟩,⟨?_,fun hx => ⟨_,he,hx⟩⟩⟩
  · rintro ⟨v,hv,hx⟩
    refine transport h ?_ hx
    rw [plus_wave,plus_wave,← neg_le_neg_iff,← negate,← negate]
    exact s.least hu hv
  rintro ⟨v,hv,hx⟩
  refine transport h ?_ hx
  rw [minus_wave,minus_wave,← neg_le_neg_iff,← negate,← negate]
  exact s.flip.least hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
