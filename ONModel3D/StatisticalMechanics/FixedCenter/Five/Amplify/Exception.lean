module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Maximum
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Clip
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Thermal
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Interpolation

/-! Exceptional coordinates, the part near the faces, and the masked
velocity on an interpolation segment, centerstep/velocity.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Transport (point point_mem)
open Coordinate (clip phi)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b h s : ℝ} {d : V → ℝ} {z : (V → ℝ) × (V → ℝ)} {i : V}
local notation "P" => ((V → ℝ) × (V → ℝ))

/-- Raise precisely the sites whose displacement or endpoint ratio is large. -/
def bad (h : ℝ) (z : P) : Finset V :=
  univ.filter fun i => h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i

def gap (b : ℝ) (d : V → ℝ) (z : P) (i : V) : ℝ :=
  (min (z.1 i) (2*b) - min (z.2 i) (2*b)) +
    (min ((d-z.2) i) (2*b) - min ((d-z.1) i) (2*b))

def edge (b : ℝ) (d : V → ℝ) (z : P) : ℝ := ∑ i, gap b d z i

/-- Instantaneous decrease in the raised price along the interpolation segment. -/
def drop (u v : E → V) (J t : E → ℝ) (d : V → ℝ) (B : Finset V) (s : ℝ) (z : P) : ℝ :=
  ∑ i, grad u v J t d B (point s z) i * (z.1 i - z.2 i)

/-- The retained part of the instantaneous decrease. -/
def via (u v : E → V) (J t : E → ℝ) (b : ℝ) (d : V → ℝ) (h : ℝ)
    (c : ℝ → ℝ) (s : ℝ) (z : P) : ℝ :=
  ∑ i, G u v J t b d (bad h z) (point s z) i *
    Heat.weightedSpeed (clip b ∘ d) c s z i

omit [DecidableEq V] in
theorem mem_bad : i ∈ bad h z ↔ h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i := by simp [bad]

omit [DecidableEq V] in
theorem notMem_bad (hi : i ∉ bad h z) : z.1 i - z.2 i < h ∧ z.1 i ≤ 2 * z.2 i := by
  simpa only [mem_bad, not_or, not_le, not_lt] using hi

omit [DecidableEq V] in
theorem measurable_bad (h : ℝ) : Measurable (bad (V := V) h) := by
  refine measurable_finset_iff.mpr fun i => measurableSet_setOfPred.mp ?_
  simp only [mem_bad]
  have hx : Measurable (fun z : P => z.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hy : Measurable (fun z : P => z.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_le measurable_const (hx.sub hy)).union
    (measurableSet_lt (measurable_const.mul hy) hx)

omit [DecidableEq V] in
theorem card_bad (h : ℝ) (z : P) :
    ((bad h z).card : ℝ) =
      ∑ i, if h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i then (1:ℝ) else 0 := by
  rw [sum_boole]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem gap_nonneg (b : ℝ) (d : V → ℝ) (ho : z.2 ≤ z.1) (i : V) : 0 ≤ gap b d z i :=
  add_nonneg (sub_nonneg.mpr (min_le_min (ho i) le_rfl))
    (sub_nonneg.mpr (min_le_min ((sub_le_sub_left ho d) i) le_rfl))

omit [DecidableEq V] in
theorem edge_nonneg (b : ℝ) (d : V → ℝ) (ho : z.2 ≤ z.1) : 0 ≤ edge b d z :=
  sum_nonneg fun i _ => gap_nonneg b d ho i

omit [DecidableEq V] in
theorem continuous_edge (b : ℝ) (d : V → ℝ) : Continuous (edge b d) := by
  unfold edge gap
  fun_prop

omit [Fintype V] [DecidableEq V] in
theorem point_between (ho : z.2 ≤ z.1) (hs : s ∈ Set.Icc (0:ℝ) 1) (i : V) :
    z.2 i ≤ point s z i ∧ point s z i ≤ z.1 i := by
  simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (ho i) (sub_nonneg.mpr hs.2)]
  · linarith only [mul_le_mul_of_nonneg_left (ho i) hs.1]

omit [DecidableEq V] in
theorem delta_le_point (ho : z.2 ≤ z.1) (hs : s ∈ Set.Icc (0:ℝ) 1) (hi : i ∉ bad h z) :
    z.1 i - z.2 i ≤ point s z i := by
  linarith only [(notMem_bad hi).2, (point_between ho hs i).1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
