module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Power

/-! Normalize a row at its chosen maximum. All fixed multiples of
the maximizing window then obey the same level comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary

open Critical Filter MeasureTheory Stress StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable)
open Length.Weak (level level_pos)
open Truncate (Strong)
open Maximum (strength strength_attained)
open scoped Topology

variable {ν : Collision.State} {s : Sequence ν} {K n : ℕ} {C δ : ℝ}

theorem Peak.comparison (d : Peak s K C δ n) {k : ℕ} (hk : 1 ≤ k) (hr : k*d.j ≤ d.A) :
    LegBound (s.β d.i) (k*d.R) d.normalized (level (s.β d.i) d.R / level (s.β d.i) (k*d.R)) := by
  have hh : k*d.R = 4*(k*d.j) := mul_left_comm _ _ _
  have hp := Nat.mul_pos hk d.positive
  have hl := d.bound hp (by rw [hh]; omega)
  have ht := strength_attained (mul_pos d.window.pos (L_pos d.window.row)).le hl.strong
  have hb : strength (s.β d.i) d.leg (k*d.R) * level (s.β d.i) (k*d.R) ≤
      d.N * level (s.β d.i) d.R := by
    rw [hh]
    exact d.best _ (Nat.le_mul_of_pos_left _ hk) hr
  have hu : LegBound (s.β d.i) (k*d.R) d.leg (strength (s.β d.i) d.leg (k*d.R)) :=
    ⟨hl.reader,hl.real,ht.2⟩
  refine (hu.scale d.N⁻¹).weaken ?_
  rw [abs_of_pos (inv_pos.mpr d.pos),le_div_iff₀ (level_pos (Length.in_band d.window.row.band) hp),
    mul_assoc,inv_mul_le_iff₀ d.pos]
  exact hb

structure Run (s : Sequence ν) (K : ℕ) (C δ : ℝ) where
  step : ℕ → ℕ
  late : Tendsto step atTop atTop
  pick : ∀ i, Peak s K C δ (step i)

namespace Run

variable (d : Run s K C δ)

def index (i : ℕ) := (d.pick i).i
def width (i : ℕ) := (d.pick i).R
def read (i : ℕ) := (d.pick i).normalized

theorem cofinal : Tendsto d.index atTop atTop :=
  tendsto_atTop_mono (fun i => (d.pick i).late) d.late

theorem grows : Tendsto d.width atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) d.late
  exact ((Nat.le_succ _).trans (d.pick i).starts).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

theorem shrinks : Tendsto (fun i => (d.width i:ℝ) / s.n (d.index i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp d.late
  filter_upwards [ht.eventually_gt_atTop (C * Real.sqrt ((1/ε)^3))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (d.pick i).small hε (hi.trans (lt_add_one _))

theorem fits (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ i in atTop, k * (d.pick i).j ≤ (d.pick i).A := by
  have ht := d.shrinks.const_mul (k:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hδ] with i hi
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (s.pos _))] at hi
  have he := hi.trans (d.pick i).width
  have hb : k*d.width i ≤ (d.pick i).A := by exact_mod_cast he
  exact (Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))).trans hb

theorem growth (hδ : 0 < δ) : Axial.Growth d.width (s.β ∘ d.index) d.read 0 := by
  refine ⟨fun k hk => ?_,1,zero_lt_one,fun k hk => ?_⟩
  · filter_upwards [d.fits hδ k] with i hi
    exact ((d.pick i).comparison hk hi).reader
  filter_upwards [d.fits hδ k] with i hi
  rw [Real.rpow_zero,one_mul,one_mul]
  exact ((d.pick i).comparison (by omega) hi).strong

theorem mass (hs : s.Bounds) :
    Tendsto (fun i => (d.width i:ℝ) * Thermal.m (s.β (d.index i))) atTop (𝓝 0) := by
  have h := d.shrinks.mul (hs.mass.comp d.cofinal)
  rw [zero_mul] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply,← mul_assoc,div_mul_cancel₀ _
    (Nat.cast_pos.mpr (s.pos _) : (0:ℝ) < s.n (d.index i)).ne']

variable {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

include d in
theorem tangent (b : Insertion.Base ν S hS p) :
    ∃ (e : Run s K C δ) (Q : FieldLaw 2) (m : Horizon.Scale ν S hS p Q),
      (∀ i, m.u i = 64*e.width i) ∧ m.β = s.β ∘ e.index := by
  have hl : Tendsto (fun i => 64*d.width i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by decide : 0 < 64)) d.grows
  have ht : Tendsto (fun i => ((64*d.width i:ℕ):ℝ) / s.n (d.index i)) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_zero] using d.shrinks.const_mul 64
  obtain ⟨j,Q,m,hj,hu,hn⟩ := s.subscale b (v := d.index)
    (fun i => Nat.mul_pos (by decide) (d.pick i).positive) hl ht
  let e : Run s K C δ := ⟨d.step ∘ j,d.late.comp hj.tendsto_atTop,fun i => d.pick (j i)⟩
  refine ⟨e,Q,m,fun i => congrFun hu i,?_⟩
  funext i
  rw [Horizon.Scale.β,hn]
  rfl

end Run

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary
end
