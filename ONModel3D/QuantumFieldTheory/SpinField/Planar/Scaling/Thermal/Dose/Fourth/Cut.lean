module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

/-! Apply the wall comparisons only at the unperturbed temperature.
The comparison constant is fixed before the choice of scale ratio,
the physical source, and the auxiliary filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Exclusion
open Delete (observe Cover)
open Delete.Bond (Sample)
open Thermal.Ring (inner radius)
open scoped Topology

local notation "μ" => XY.freeState betaChi

theorem cuts (ht : Current.BoundedTwist) {m : ℝ} (hm : 0 < m) (C : ℝ) :
    ∃ z : Cost, ∀ {B K : ℕ} {ι : Type} {l : Filter ι} {N : ι → ℕ}
      {v : Belt Sample B K} {P : ι → Wall.Pair} {d : ℝ},
      Preparation l v N (fun i => observe (P i) B K (N i)) m →
      (∀ c > C, ∀ᶠ i in l, Cover (P i) B K (N i) d c) →
      ∀ᶠ i in l, ∃ Q, Cut v ((observe (P i) B K (N i)).trial v (N i) m d)
        z (N i) betaChi 0 Q := by
  obtain ⟨A,hA,ha⟩ := Delete.Cover.single_eventual ht C
  obtain ⟨D,hD,hd⟩ := Delete.Cover.eventual ht C
  obtain ⟨z,_,hz⟩ := uniform_cut ht hm hA hD
  refine ⟨z,?_⟩
  intro B K ι l N v P d h hc
  have hg : ∀ᶠ i in l, Wall.Geometry (P i) B K (N i) := h.position
  have hs := ha v h.spin (fun n b => congrFun (h.law n) b) l N P m d h.large hg hc
  have hh := hd l N P B K d hg hc
  filter_upwards [hg,hs,hh] with i hi hs' hd'
  exact ⟨_,hz v h.spin (congrFun (h.law _)) hi hs' hd'
    (fun _ hb => Exclusion.Fourth.bound hi hb.1) betaChi ⟨betaChi_pos.le,le_rfl⟩⟩

variable {B K n : ℕ} {ι : Type} {l : Filter ι} {u : ℕ → ℕ} {j : ι → ℕ}
  {v : Belt Sample B K} {P : ι → Wall.Pair} {d m : ℝ} {z : Cost}

theorem read (h : (v.law n betaChi).toMeasure.map v.spin = Wall.vacuum) (p : Wall.Pair)
    (m d : ℝ) :
    ((observe p B K n).trial v n m d).read v.spin (v.law n betaChi) false =
      Wall.nearScale B K d * ∫ σ, p.X σ ∂Wall.vacuum := by
  let f := fun σ => Wall.nearScale B K d * p.front σ
  have hw : Measurable f := measurable_const.mul p.front.continuous.measurable
  change (∫ ω, f (v.spin ω) ∂(v.law n betaChi).toMeasure) = _
  rw [← integral_map v.measurable.aemeasurable hw.aestronglyMeasurable,h]
  change (∫ σ, Wall.nearScale B K d * p.front σ ∂Wall.vacuum) = _
  rw [integral_const_mul]
  refine congrArg (Wall.nearScale B K d * ·) ?_
  simpa [Wall.Pair.front] using
    (Wall.pull (A := p.A) p.X (H := fun _ => (1:ℝ)) measurable_const
      (fun _ _ _ => rfl) (integrable_const _)).symm

theorem frequent [l.NeBot]
    (hj : Tendsto j l atTop)
    (h : Preparation l v (u ∘ j) (fun i => observe (P i) B K (u (j i))) m)
    (hx : Tendsto (fun i => ∫ σ, (P i).X σ ∂Wall.vacuum) l (𝓝 0))
    (hc : ∀ᶠ i in l, ∃ Q, Cut v ((observe (P i) B K (u (j i))).trial v (u (j i)) m d)
      z (u (j i)) betaChi 0 Q) :
    ∃ᶠ i in atTop, z.lower B d / 2 * inner B K ^ d ≤ pairing id μ (inner B K) (u i) := by
  have hμ (n) : (v.law n betaChi).toMeasure.map v.spin = (μ).toMeasure :=
    (h.marginal n betaChi).trans (by rw [Ring.Lattice.state_critical])
  have hp := mul_pos (z.lower_pos v.collar d) (Real.rpow_pos_of_pos
    (Ring.inner_pos v.collar v.size) d)
  have hl := (hx.const_mul (Wall.nearScale B K d)).const_mul (z.factor * (4*z.single))
  rw [mul_zero,mul_zero] at hl
  refine hj.frequently (Eventually.frequently ?_)
  filter_upwards [(h.charged d).eventually_good,hc,hl.eventually_le_const (half_pos hp)]
    with i hi hi' he
  obtain ⟨Q,hQ⟩ := hi'
  have hb := hQ.compare hi
  rw [read (hμ _) (P i)] at hb
  have hpair : v.window.pair (u (j i)) betaChi = pairing id μ (inner B K) (u (j i)) :=
    Ring.Lattice.pairing_map v.measurable (hμ _) _ _
  rw [hpair,mul_zero,mul_zero,add_zero] at hb
  have hm := hb.trans (add_le_add_left (min_le_left ..) _)
  linarith only [hm,he]

/-- The endpoints can depend on the ratio. Only their common
mass threshold and the bound on the two covers must be uniform. -/
def Sources (u : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ B > 8, ∃ m > (0:ℝ), ∃ C : ℝ, ∃ᶠ K in atTop,
    ∃ (v : Belt Sample B K) (ι : Type) (l : Filter ι) (j : ι → ℕ) (P : ι → Wall.Pair),
      l.NeBot ∧ Tendsto j l atTop ∧
      Preparation l v (u ∘ j) (fun i => observe (P i) B K (u (j i))) m ∧
      (∀ c > C, ∀ᶠ i in l, Cover (P i) B K (u (j i)) d c) ∧
      Tendsto (fun i => ∫ σ, (P i).X σ ∂Wall.vacuum) l (𝓝 0)

def Lower (u : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ᶠ i in atTop, c*t^d ≤ pairing id μ t (u i)

theorem Sources.lower (h : Sources u d) (ht : Current.BoundedTwist) : Lower u d := by
  obtain ⟨B,hB,m,hm,C,hK⟩ := h
  obtain ⟨z,hz⟩ := cuts ht hm C
  have hl : Tendsto (inner B) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_natCast_atTop_atTop.const_div_atTop _,
      (eventually_ge_atTop 256).mono fun _ hk => Ring.inner_pos hB hk⟩
  refine ⟨z.lower B d/2,half_pos (z.lower_pos hB d),hl.frequently (hK.mono ?_)⟩
  rintro K ⟨v,ι,l,j,P,hne,hj,hs,hc,hx⟩
  exact frequent hj hs hx (hz hs hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
end
