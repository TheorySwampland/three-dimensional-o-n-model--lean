module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection

/-! Convert the original subvolume history into a bound on every
smaller reflection form. The common-record property gives the exact
coefficient at radius one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Thermal.Bond (D direction width D_pos)
open Barrier.Compact (StrongOn Retained)
open Equator.Law (dimension)
open Equator.Rigid (Measured)

variable {s : Spacing} {v : Magnetic Q} {ρ K : ℝ} {l : Filter ℕ}

theorem relative {a : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto u l atTop) (hm : ∀ᶠ i in l, Retained ν ρ K (u i))
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ i in l, D ν (width a (u i)) / D ν (width 1 (u i)) ≤ K * a^(-ρ) := by
  have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).const_mul_atTop ha
  filter_upwards [hm,hh.eventually_ge_atTop 4] with i hi hj
  let R := width 1 (u i)
  have h₁ : 1 ≤ width a (u i) := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    ((one_mul _).trans_le hj)
  have h₂ : width a (u i) ≤ R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))
      (by norm_num)
  have hR := zero_lt_one.trans_le (h₁.trans h₂)
  have hx := hi.2 _ h₁ h₂
  change width a (u i)^ρ * D ν (width a (u i)) ≤ K * R^ρ * D ν R at hx
  rw [show width a (u i) = a * R from by unfold R width; ring,
    Real.mul_rpow ha.le hR.le] at hx
  change D ν (width a (u i)) / D ν R ≤ _
  rw [show width a (u i) = a * R from by unfold R width; ring,
    div_le_iff₀ (D_pos hν _),Real.rpow_neg ha.le]
  have h₃ := Real.rpow_pos_of_pos ha ρ
  have h₄ := Real.rpow_pos_of_pos hR ρ
  field_simp
  exact le_of_mul_le_mul_right (by linarith only [hx]) h₄

theorem size_unit {R : Row} (Q : FieldLaw 2) (Δ : ℝ) :
    size Q Δ unit R = Row.pair Q R (R.invert Δ) := by rw [size,Row.shrink_unit]

theorem unit_estimate {R : Row} {y : Magnetic Q} (hp : Positive Q Δ)
    (hc : Stress.ConformalLaw Q Δ) (hi : AEStronglyMeasurable[info interior] v Q.toMeasure)
    (hr : R.inside) (hx : R.square Q) (hy : RealizesRow (remote Δ R) y) :
    |⟪v,y⟫_ℝ| ≤ ‖v‖ * Real.sqrt (size Q Δ unit R) := by
  let E := {z : Magnetic Q | |⟪z,y⟫_ℝ| ≤ ‖z‖ * Real.sqrt (size Q Δ unit R)}
  have he : IsClosed E := isClosed_le (continuous_id.inner continuous_const).abs
    (continuous_norm.mul continuous_const)
  suffices v ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨T,z,ht,hw,hh⟩ := approximate_row hi hε
  refine ⟨z,?_,hh⟩
  have hT := scaled_inside ht Δ
  have hs : (T.shrink Δ four).square Q := hw.square.move hc ht.1 four 0
  have h₁ := hp.cauchy hc hT hr hs hx
  have h₂ := Row.pair_sq hs (hs.invert hc hT.good)
  rw [← Row.pair_invert hc hT.good hT.good,Row.shrink_pair hc ht.1] at h₂
  have h₃ := le_of_sq_le_sq (h₂.trans_eq (sq _).symm) (Row.pair_nonneg ..)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_right h₃ (hp.nonneg hc hr hx))
  rw [← hw.inner hw,real_inner_self_eq_norm_sq] at h₄
  change |⟪z,y⟫_ℝ| ≤ ‖z‖ * Real.sqrt (size Q Δ unit R)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,size_unit,Real.sq_sqrt (hp.nonneg hc hr hx),
    hw.inner hy,Row.pair_move hc ht.1 (remote_out hr Δ).1 four 0]
  have he' : (remote Δ R).shrink Δ four = R.invert Δ := by
    rw [remote,Row.shrink_shrink,
      show Stress.Multiple.Expansion.Window.width four quarter = unit by
        apply Subtype.ext
        norm_num [Stress.Multiple.Expansion.Window.width,four,quarter,unit],Row.shrink_unit]
  change Row.pair Q (T.shrink Δ four) ((remote Δ R).shrink Δ four) ^ 2 ≤ _
  rwa [he']

def Bounded (Q : FieldLaw 2) (Δ ρ K : ℝ) (v : Magnetic Q) : Prop :=
  ∀ (s : Spacing), s.val ≤ 1 → ∀ R : Row, R.inside → R.square Q →
    ∀ y : Magnetic Q, RealizesRow (remote Δ R) y →
      |⟪v,y⟫_ℝ| ≤ K * (s.val/8)^(-ρ) * Real.sqrt (size Q Δ s R)

theorem record [l.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hk : l ≤ atTop)
    (hv : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v)
    (hm : ∀ᶠ i in l, Retained ν ρ K (u i)) (hK : 0 < K) :
    Bounded Q (dimension f Q) ρ K v := by
  intro t ht R hr hx y hy
  have hc := conformal hν hS hf hw h.cluster
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster hc
  have h₁ : 0 < t.val := t.property
  exact control hν hS hf h hk hv hp hc ht (by positivity)
    (relative hν (h.strict.tendsto_atTop.mono_left hk) hm (by positivity)
      (by linarith only [ht])) hr hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end
