module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Translation

/-! A bound away from the diagonal gives one local Lipschitz constant
for all snapshots of the same lattice unit. The displacement stays
fixed while the two bump widths tend to zero. Rotation invariance then
gives the axial modulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open NonGaussian.Harmonic
open Collision.Split (bump bump_at bump_concentrates concentrates_of_bumps)
open Collision.Pole (tip tip_norm tip_ne_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open Return (Tail)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {x y : Point 2} {ε : ℝ}

theorem reading_lipschitz_on (h : SeparatedBound ν z) (k : ℕ) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) ≤ C * dist v y := by
  obtain ⟨r,C,hr,hC,ht⟩ := uniform_translation_on h k y x hxy.symm
  refine ⟨min r (dist x y), C, lt_min hr (dist_pos.mpr hxy), hC, ?_⟩
  intro S μ U hs v hv
  obtain ⟨hvr,hvd⟩ := lt_min_iff.mp hv
  have hvx : v ≠ x := fun he => (he ▸ hvd : dist x y < dist x y).false
  let u := v - y
  have hu : ‖u‖ < r := by rwa [dist_eq_norm] at hvr
  have hshift : Concentrates (fun j => shiftProbe u (bump y j)) v := by
    refine concentrates_of_bumps Rotation.radius_tendsto fun j => ?_
    simpa only [u, add_sub_cancel] using (bump_at y j).shift u
  have ha := hs.repeat_reading k hvx _ _ hshift (bump_concentrates x)
  have hb := hs.repeat_reading k hxy.symm _ _ (bump_concentrates y) (bump_concentrates x)
  rw [reading_comm μ k x v, reading_comm μ k x y, Real.dist_eq, dist_eq_norm]
  refine le_of_tendsto (ha.sub hb).abs ?_
  filter_upwards [Rotation.radius_tendsto.eventually_le_const hr] with j hj
  have hd : Tendsto (fun m => Spatial.point m (Spatial.index m u)) atTop (𝓝 u) :=
    Spatial.grid_limit tendsto_id tendsto_const_nhds
  have hm := (hs.continuous_shift_repeated k (bump y j) (bump x j)).continuousAt.tendsto.comp hd
  refine le_of_tendsto_of_tendsto (hm.sub_const _).abs (hd.norm.const_mul C) ?_
  filter_upwards [hd.norm.eventually_le_const hu] with m hm'
  exact ht hs _ _ ((bump_at y j).mono hj) ((bump_at x j).mono hj) _
    ⟨Magnetic.mesh m, Spatial.index m u, rfl⟩ hm'

theorem reading_continuous_on (h : SeparatedBound ν z) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) < ε := by
  obtain ⟨r,C,hr,hC,hb⟩ := reading_lipschitz_on h k hxy
  refine ⟨min r (ε/C), lt_min hr (div_pos he hC), ?_⟩
  intro S μ U hs v hv
  have hd := lt_min_iff.mp hv
  exact (hb hs hd.1).trans_lt ((lt_div_iff₀' hC).mp hd.2)

theorem reading_radial_on (h : SeparatedBound ν z) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ {t : ℝ}, dist t (radius (x-y)) < δ →
        dist (reading μ k 0 (t • tip)) (reading μ k x y) < ε := by
  have ht := smul_ne_zero (radius_pos (sub_ne_zero.mpr hxy)).ne' tip_ne_zero
  obtain ⟨δ,hδ,hb⟩ := reading_continuous_on h k ht.symm he
  refine ⟨δ,hδ,?_⟩
  intro S μ U hs t hclose
  rw [hs.radial k hxy]
  refine hb hs ?_
  rwa [dist_eq_norm, ← sub_smul, norm_smul, tip_norm, mul_one, ← dist_eq_norm]

theorem reading_lipschitz (h : Regular ν z Δ) (k : ℕ) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) ≤ C * dist v y := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := reading_lipschitz_on h.separated k hxy
  exact ⟨δ,C,hδ,hC,fun {_ _ _} hs {_} hv => hb hs.snapshot hv⟩

theorem reading_continuous (h : Regular ν z Δ) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ {v : Point 2}, dist v y < δ →
        dist (reading μ k x v) (reading μ k x y) < ε := by
  obtain ⟨δ,hδ,hb⟩ := reading_continuous_on h.separated k hxy he
  exact ⟨δ,hδ,fun {_ _ _} hs {_} hv => hb hs.snapshot hv⟩

theorem reading_radial (h : Regular ν z Δ) (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ {t : ℝ}, dist t (radius (x-y)) < δ →
        dist (reading μ k 0 (t • tip)) (reading μ k x y) < ε := by
  obtain ⟨δ,hδ,hb⟩ := reading_radial_on h.separated k hxy he
  exact ⟨δ,hδ,fun {_ _ _} hs {_} hv => hb hs.snapshot hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
