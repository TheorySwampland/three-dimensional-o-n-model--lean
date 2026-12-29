module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Physical scaling preserves the two shoulder bounds. The
opening controls the relative width of the entire active strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p N t u x δ : ℝ} {j : End}

def span (p N : ℝ) := N*(2*p)
def roof (p N t x : ℝ) := N * profile p t (x/N)

theorem span_pos (hp : Small p) (hN : 0 < N) : 0 < span p N :=
  mul_pos hN (mul_pos two_pos hp.pos)

theorem normalized (hN : 0 < N) (hx : x ∈ Icc 0 (span p N)) : x/N ∈ Icc 0 (2*p) :=
  ⟨div_nonneg hx.1 hN.le,(div_le_iff₀' hN).mpr hx.2⟩

theorem interior (hN : 0 < N) (hx : x ∈ Ioo 0 (span p N)) : x/N ∈ Ioo 0 (2*p) :=
  ⟨div_pos hx.1 hN,(div_lt_iff₀' hN).mpr hx.2⟩

theorem roof_strict (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (j : End) (hx : x ∈ Ioo 0 (span p N)) :
    StrictMonoOn (fun t => roof p N t x) (range p j) :=
  fun _ ht _ hu htu => mul_lt_mul_of_pos_left
    (strict_profile hp hb j (interior hN hx) ht hu htu) hN

theorem roof_mono (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hu : u ∈ range p j) (htu : t ≤ u) (hx : x ∈ Icc 0 (span p N)) :
    roof p N t x ≤ roof p N u x :=
  mul_le_mul_of_nonneg_left (ordered_profile hp hb ht hu htu (normalized hN hx)) hN.le

theorem roof_continuous (hp : Small p) (j : End) (N x : ℝ) :
    ContinuousOn (fun t => roof p N t x) (range p j) :=
  continuousOn_const.mul (continuous_profile hp j _)

theorem roof_measurable (p N t : ℝ) : Measurable (roof p N t) :=
  measurable_const.mul ((measurable_profile p t).comp (measurable_id.div_const _))

theorem roof_smooth (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j) :
    Strip.Smooth (span p N) (roof p N t) := by
  refine ⟨roof_measurable ..,?_,?_⟩
  · intro x hx
    rw [roof,abs_mul,abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left (height hp hb ht (normalized hN hx)) hN.le
  intro x hx
  refine ⟨slope p t (x/N),slope_bound hp hb ht (normalized hN hx),?_⟩
  intro y hy
  have h := remainder hp hb ht (normalized hN hx) (normalized hN hy)
  have h₀ : roof p N t y - roof p N t x - slope p t (x/N)*(y-x) =
      N*(profile p t (y/N) - profile p t (x/N) - slope p t (x/N)*(y/N-x/N)) := by
    rw [roof,roof]
    field_simp
  rw [h₀,abs_mul,abs_of_pos hN]
  refine (mul_le_mul_of_nonneg_left h hN.le).trans ?_
  rw [← sub_div,show N*(40*((y-x)/N)^2) = 40/N*(y-x)^2 by field_simp]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ hN (span_pos hp hN),span]
  linarith only [mul_le_mul_of_nonneg_left hb hN.le,hN]

theorem clearance (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (hδ : 160*p ≤ δ)
    (ht : t ∈ range p j) (hu : u ∈ range p j) (hx : x ∈ Icc 0 (span p N)) :
    roof p N u x - roof p N t x ≤ δ / span p N * min x (span p N-x)^2 := by
  have h := width hp hb ht hu (normalized hN hx)
  rw [roof,roof,← mul_sub]
  refine (mul_le_mul_of_nonneg_left h hN.le).trans ?_
  have he : 2*p - x/N = (span p N-x)/N := by rw [span]; field_simp
  rw [he,min_div_div_right hN.le]
  have hq (z : ℝ) : N*(80*(z/N)^2) = 80/N*z^2 := by field_simp
  rw [hq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ hN (span_pos hp hN),span]
  linarith only [mul_le_mul_of_nonneg_left hδ hN.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
