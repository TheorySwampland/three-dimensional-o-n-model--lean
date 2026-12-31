module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Primary.Unit

/-! The bare spin is negligible at a diverging primary maximum.
Its distance to the outer leg stays in the original pair window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary

open Critical Filter MeasureTheory Stress StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable)
open Length.Weak (level)
open Horizon (Scale)
open Axial (poleTest)
open scoped Topology

variable {ν : Collision.State} {s : Sequence ν} {K n : ℕ} {C δ : ℝ}
    {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ : ℝ} {m : Scale ν S hS p Q}

private theorem estimate {N L t x v B a : ℝ} (hN : 0 < N) (ht : 0 < t) (ha : 0 < a)
    (hx : 0 ≤ x) (hx' : x ≤ C*L^2) (hc : 0 < C)
    (hl : a*L^2 < N*v) (hb : t*v ≤ B) :
    |N⁻¹ * (t * (x/2))| ≤ C*B/a := by
  rw [abs_of_nonneg (by positivity),le_div_iff₀ ha,mul_assoc,inv_mul_le_iff₀ hN]
  calc
    t * (x/2) * a ≤ t * (C*L^2) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((half_le_self hx).trans hx') ht.le) ha.le
    _ = C*t*(a*L^2) := by ring
    _ ≤ C*t*(N*v) := mul_le_mul_of_nonneg_left hl.le (by positivity)
    _ = N*(C*(t*v)) := by ring
    _ ≤ N*(C*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc.le) hN.le

theorem Peak.spin (d : Peak s K C δ n) {u : Site} (hu : ‖u‖ ≤ 32*(d.R:ℝ))
    {t B : ℝ} (ht : 0 < t) (hb : t * level (s.β d.i) d.R ≤ B) :
    |d.normalized (fun σ => t * (σ u).val 0)| ≤ C*B/((n:ℝ)+1) := by
  let x := d.z + d.g.act u
  have he : d.leg (fun σ => t * (σ u).val 0) = t * (s.pair d.i x d.y / 2) :=
    (mean_isotropic d.window.row).leg_spin (expect_reader d.window.row 1) d.z d.y (d.g.act u) t
  have hx : 0 ≤ s.pair d.i x d.y := by
    rw [pair,d.window.row.state]
    exact (Length.Return.Active.of_mem (Length.in_band d.window.row.band)).corr_nonneg _
  have hg : 32*(d.A:ℝ) ≤ ‖d.y-x‖ := by
    have hz := norm_sub_le (d.y-x) (-(d.g.act u))
    rw [norm_neg,Flip.norm_act,show d.y-x - -d.g.act u = d.y-d.z by unfold x; abel] at hz
    have hh : (d.R:ℝ) ≤ 4*d.A := by exact_mod_cast Nat.mul_le_mul_left 4 d.ends
    linarith only [hu,hz,hh,d.gap,Nat.cast_nonneg (α := ℝ) d.A]
  rw [normalized,Pi.smul_apply,smul_eq_mul,he]
  exact estimate d.pos ht (by positivity) hx (d.window.upper _ _ hg) d.window.pos d.large hb

namespace Run

variable (d : Run s K C δ)

def pole (i : ℕ) := vector 0 (32*d.width i)

theorem negligible (hs : s.Bounds) (r : Bond.Radial Q Δ μ)
    (hu : ∀ i, m.u i = 64*d.width i) (hβ : m.β = s.β ∘ d.index) :
    Tendsto (fun i => d.read i (poleTest m r d.pole i)) atTop (𝓝 0) := by
  have hm := d.mass hs
  change Tendsto (fun i => (d.width i:ℝ)*Thermal.m ((s.β ∘ d.index) i)) atTop (𝓝 0) at hm
  rw [← hβ] at hm
  obtain ⟨B,_,hb⟩ := Axial.unit_level r hu hm
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp d.late
  have he : Tendsto (fun i => C*B/((d.step i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 ht)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hb,he.eventually_lt_const hε] with i hi hh
  rw [Real.dist_eq,sub_zero]
  have hn : ‖d.pole i‖ ≤ 32*(d.width i:ℝ) := by rw [pole,vector_norm,Nat.cast_mul,Nat.cast_ofNat]
  rw [hβ] at hi
  exact ((d.pick i).spin hn (Axial.unit_pos m r i) hi).trans_lt hh

end Run

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Sequence.Primary
end
