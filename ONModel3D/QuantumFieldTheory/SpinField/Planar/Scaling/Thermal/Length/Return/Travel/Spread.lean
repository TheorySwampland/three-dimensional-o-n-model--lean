module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Local Lipschitz continuity of the repeated collision reading.
The same radius and constant apply to both displaced centers within
a neighborhood. They depend on the chosen separated tail, not on
the widths of the shrinking test functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open NonGaussian.Harmonic
open Collision.Split (bump bump_at bump_concentrates concentrates_of_bumps)
open Collision.Pole (tip tip_norm tip_ne_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open FirstZero.Orbit (reading reading_comm)
open FirstZero.Return (Tail)
open scoped Topology

variable {ν : Path} {z : UnitFn} {x y : Point 2} {ε : ℝ} {U : Tail}
    {S : LatticeFamily} {μ : FieldLaw 2}

/-- Move either of two nearby first centers while the second
center may also vary in its own separated neighborhood. -/
theorem reading_shift (h : SeparatedBound ν z U) (k : ℕ) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2},
      Snapshot ν S z μ U → ∀ {u v w : Point 2}, dist u x < δ → dist v x < δ → dist w y < δ →
        dist (reading μ k u w) (reading μ k v w) ≤ C * dist u v := by
  obtain ⟨r,C,hr,hC,ht⟩ := uniform_translation_on h k x y hxy
  refine ⟨min (r/2) (dist x y/2),C,lt_min (half_pos hr) (half_pos (dist_pos.mpr hxy)),hC,?_⟩
  intro S μ hs u v w hu hv hw
  obtain ⟨hur,hud⟩ := lt_min_iff.mp hu
  obtain ⟨hvr,hvd⟩ := lt_min_iff.mp hv
  obtain ⟨hwr,hwd⟩ := lt_min_iff.mp hw
  have sep (p) (hp : dist p x < dist x y/2) : p ≠ w := by
    intro he
    rw [he] at hp
    linarith only [hp,hwd,dist_triangle_left x y w]
  let d := u-v
  have hd : ‖d‖ < r := by
    rw [show d = u-v from rfl,← dist_eq_norm]
    linarith only [hur,hvr,dist_triangle_right u v x]
  have hshift : Concentrates (fun j => shiftProbe d (bump v j)) u := by
    refine concentrates_of_bumps Rotation.radius_tendsto fun j => ?_
    simpa only [d,add_sub_cancel] using (bump_at v j).shift d
  have ha := hs.repeat_reading k (sep u hud) _ _ hshift (bump_concentrates w)
  have hb := hs.repeat_reading k (sep v hvd) _ _ (bump_concentrates v) (bump_concentrates w)
  rw [Real.dist_eq,dist_eq_norm]
  refine le_of_tendsto (ha.sub hb).abs ?_
  filter_upwards [Rotation.radius_tendsto.eventually_le_const (half_pos hr)] with j hj
  have hlim : Tendsto (fun m => Spatial.point m (Spatial.index m d)) atTop (𝓝 d) :=
    Spatial.grid_limit tendsto_id tendsto_const_nhds
  have hm := (hs.continuous_shift_repeated k (bump v j) (bump w j)).continuousAt.tendsto.comp hlim
  refine le_of_tendsto_of_tendsto (hm.sub_const _).abs (hlim.norm.const_mul C) ?_
  filter_upwards [hlim.norm.eventually_le_const hd] with m hm'
  exact ht hs _ _ (Rotation.recenter (bump_at v j) (by linarith only [hvr,hj]))
    (Rotation.recenter (bump_at w j) (by linarith only [hwr,hj])) _
    ⟨Magnetic.mesh m,Spatial.index m d,rfl⟩ hm'

theorem reading_lipschitz_on (h : SeparatedBound ν z U) (k : ℕ) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2},
      Snapshot ν S z μ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) ≤ C * dist v y := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := reading_shift h k hxy.symm
  refine ⟨δ,C,hδ,hC,fun {S μ} hh {v} hv => ?_⟩
  rw [reading_comm μ k x v,reading_comm μ k x y]
  exact hs hh hv (by simpa using hδ) (by simpa using hδ)

theorem reading_continuous_on (h : SeparatedBound ν z U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2},
      Snapshot ν S z μ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) < ε := by
  obtain ⟨r,C,hr,hC,hb⟩ := reading_lipschitz_on h k hxy
  refine ⟨min r (ε/C), lt_min hr (div_pos he hC), ?_⟩
  intro S μ hs v hv
  have hd := lt_min_iff.mp hv
  exact (hb hs hd.1).trans_lt ((lt_div_iff₀' hC).mp hd.2)

theorem reading_radial_on (h : SeparatedBound ν z U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2},
      Snapshot ν S z μ U → ∀ {t : ℝ}, dist t (radius (x-y)) < δ →
        dist (reading μ k 0 (t • tip)) (reading μ k x y) < ε := by
  have ht := smul_ne_zero (radius_pos (sub_ne_zero.mpr hxy)).ne' tip_ne_zero
  obtain ⟨δ,hδ,hb⟩ := reading_continuous_on h k ht.symm he
  refine ⟨δ,hδ,?_⟩
  intro S μ hs t hclose
  rw [hs.radial k hxy]
  refine hb hs ?_
  rwa [dist_eq_norm, ← sub_smul, norm_smul, tip_norm, mul_one, ← dist_eq_norm]

/-- Move the two centers independently inside a ball off the diagonal. -/
theorem Snapshot.reading_lipschitz (h : Snapshot ν S z μ U) (k : ℕ) :
    LocallyLipschitzOn {p : Point 2 × Point 2 | p.1 ≠ p.2}
      (fun p => reading μ k p.1 p.2) := by
  intro p hp
  change p.1 ≠ p.2 at hp
  obtain ⟨r,C,hr,hC,hs⟩ := reading_shift h.toSeparatedBound k hp
  obtain ⟨s,D,ht,hD,hts⟩ := reading_shift h.toSeparatedBound k hp.symm
  refine ⟨⟨C+D,(add_pos hC hD).le⟩,Metric.ball p (min r s),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hr ht)),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hu hv
  have h₁ := hs h (hu.1.trans_le (min_le_left ..)) (hv.1.trans_le (min_le_left ..))
    (hu.2.trans_le (min_le_left ..))
  have h₂ := hts h (hu.2.trans_le (min_le_right ..)) (hv.2.trans_le (min_le_right ..))
    (hv.1.trans_le (min_le_right ..))
  rw [reading_comm μ k u.2 v.1,reading_comm μ k v.2 v.1] at h₂
  refine (dist_triangle _ (reading μ k v.1 u.2) _).trans ((add_le_add h₁ h₂).trans ?_)
  change _ ≤ (C+D) * dist u v
  rw [Prod.dist_eq,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hC.le)
    (mul_le_mul_of_nonneg_left (le_max_right ..) hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
