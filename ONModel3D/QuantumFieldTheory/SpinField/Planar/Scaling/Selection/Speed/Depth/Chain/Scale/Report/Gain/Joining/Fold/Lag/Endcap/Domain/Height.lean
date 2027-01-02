module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Height
import Mathlib.Tactic.Positivity

/-! A fixed visit can use any terminal radius up to the full window, even when the original insertion was made at a shorter negative depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

theorem cover (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J)
    (hl : l ≤ atTop) (hm : 1 < width m) (R : Spacing) (L s : ℕ) :
    ∀ᶠ n in l, ∀ j ≤ actual w J n,
      (width m:ℝ)^(actual w J n) ≤ R.val*width (Relay.Epoch.depth m L s n j) := by
  filter_upwards [Relay.Epoch.reserve hw hc hl hm R L s 0] with n hn j hj
  refine (hn _ le_rfl).2.trans (mul_le_mul_of_nonneg_left ?_ R.property.le)
  simp only [Relay.Epoch.depth,Chain.Scale.width_radius,Nat.cast_le]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm.le (by unfold Depth.move; omega))

theorem all_walls (hw : Meet.PositiveScale l w) (hc : Depth.Common l w J) (hl : l ≤ atTop)
    (hm : 1 < width m) (hB : 1 ≤ B) (L s : ℕ)
    (hU : ∀ᶠ n in l, Depth.cell ν S p U (Relay.Epoch.shift m L s) (log (width m)) n)
    {P : ℕ → Prop}
    (hP : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U → P i) :
    ∀ᶠ n in l, ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
    (B:ℝ)^i*r.val ≤ (width m:ℝ)^(actual w J n) →
    P (Relay.Layout.wall (Relay.Epoch.depth m L s n j) B R r i) := by
  have hb : 1 < (width m:ℝ) := Nat.one_lt_cast.mpr hm
  filter_upwards [Relay.Epoch.within hw hc s,
    Magnetic.Word.Wall.wall_window hw hc hl (Real.log_pos hb) hB hU hP (log (width m))]
    with n hn hv j hj r hr i hi
  rw [Relay.Epoch.wall m L s R r B i (hj.trans hn)]
  have he : exp (log (width m)*(actual w J n:ℝ)) = (width m:ℝ)^(actual w J n) := by
    rw [mul_comm,Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans hb)]
  apply hv
  · rw [Real.exp_neg,he,← one_div]
    exact div_le_div₀ r.property.le hr (by positivity) (pow_le_pow_right₀ hb.le hj)
  rw [← mul_div_assoc,he]
  exact (div_le_self (by positivity) (one_le_pow₀ hb.le)).trans hi

variable {H : ℝ → ℝ} {β : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : 1 < width m) (hβ : 0 < β) (hH : Envelope H (log (width m)))
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q (log (width L)) (log (width m))) w)
    (hc : Depth.Common (Depth.visit ν S p Q (log (width L)) (log (width m))) w J)
    (hU : U ∈ 𝓝 Q)

include hν hS hp hm hβ hH hv hw hc hU

open Network.Eliminate (low sampleMesh)
open Network.Flow.Mark (Book)

variable {κ : Type} [Fintype κ] {b : Book κ} {d A₀ C b₀ : ℝ}
    [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)}

local notation "X₀" => Short.inner hν R b.unit b.base b.left
local notation "Y₀" => Short.outer hν R b.unit b.base b.right

theorem height (hB : 1 ≤ B)
    (he : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
      Height.Effective e ν A₀ C b₀ B i (X₀ i) (Y₀ i)) (s n₀ : ℕ) :
    ∀ᶠ n in Depth.visit ν S p Q (log (width L)) (log (width m)),
      ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
      (B:ℝ)^i*r.val ≤ (width m:ℝ)^(actual w J n) →
      let t := Relay.Layout.wall (Relay.Epoch.depth m L s n j) B R r i
      n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t (X₀ t) (Y₀ t) := by
  let P := fun i => n₀ ≤ i ∧ Height.Effective e ν A₀ C b₀ B i (X₀ i) (Y₀ i)
  have hP : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U → P i := by
    filter_upwards [he,eventually_ge_atTop n₀] with i hi hn hw using ⟨hn,hi hw⟩
  exact all_walls hw hc inf_le_left hm hB L s
    (Relay.Epoch.visit hν hS hp hm hβ hH hv hw hc hU s) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain
end
