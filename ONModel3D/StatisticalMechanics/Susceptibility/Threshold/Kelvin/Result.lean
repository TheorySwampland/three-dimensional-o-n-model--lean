module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Concentrate
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! Approximate the magnetic leg by a reflected smooth window. Choose
the window first and then take the lattice limit at this fixed window.
The conversion factor depends only on the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read (gain observation)
open Equator.Rigid.Special (primaryLaws)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u s : ℕ → ℕ}
    {Q : FieldLaw 2} {z : Point 2} {r : ℝ}

theorem approximate {p : Ultrafilter ℕ} {v : ℕ → Site}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hu : ∀ i, u i = 2*s i) (hz : radius z = 1/2)
    (hv : ∀ i, position (reciprocal (u i) (h.pos i)) (v i) = z)
    (L : ℕ → Bond.Observable →ₗ[ℝ] ℝ)
    (hl : ∃ C, ∀ᶠ i in p, ∀ w, ‖w-v i‖ ≤ (s i:ℝ)/1024 →
      |L i (Pairing.leg ν (s i) w 0) - L i (Pairing.leg ν (s i) (v i) 0)| ≤
        C * (‖w-v i‖ / (s i:ℝ)))
    (hb : ∃ B, ∀ᶠ i in p, |L i (Pairing.leg ν (s i) (v i) 0)| ≤ B) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ r, 0 < r → r < δ → ∀ (hr : r < 1/16) (b : Bump z r),
      ∀ᶠ i in p, |L i (observation ν hS f Q (dimension f Q) unit (atom b hz hr) (h.pos i)) -
        normal (dimension f Q) * L i (Pairing.leg ν (s i) (v i) 0)| < ε := by
  intro ε hε
  obtain ⟨C,hC⟩ := hl
  obtain ⟨B,hB⟩ := hb
  let Δ := dimension f Q
  let N := normal Δ
  let error (t : ℝ) := (|N| + (t + |N| * t)) * (|C| * (2*t)) + (t + |N| * t) * |B|
  have he : Tendsto error (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous error := by unfold error; fun_prop
    simpa only [show error 0 = 0 by simp [error]] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨ht,ht'⟩,he'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2048 by norm_num))).and
      (he.eventually_lt_const hε)).exists
  obtain ⟨δ,hδ,hs⟩ := Bump.near Δ hz ht
  refine ⟨δ,hδ,fun r _ hrδ hr b => ?_⟩
  obtain ⟨hm,hs'⟩ := hs r hrδ hr b
  let a i := reciprocal (u i) (h.pos i)
  let g := transform Δ b.g
  let W i := factor ν S f Q (a i) (s i) * gridMass (a i) g
  have hw : Tendsto W (p : Filter ℕ) (𝓝 (N * ∫ x, g x)) :=
    ((factor_limit hν hS hf hQ h hu).mul
      (Critical.tendsto_gridMass (vanishing_reciprocal h.strict h.pos) g)).mono_left hk
  filter_upwards [hC,hB,Metric.tendsto_nhds.mp hw t ht] with i hi hi' hw'
  rw [Real.dist_eq] at hw'
  have h₁ : |W i - N| ≤ t + |N| * t := by
    rw [show W i - N = W i - N * (∫ x, g x) + N * ((∫ x, g x) - 1) by ring]
    refine (abs_add_le ..).trans (add_le_add hw'.le ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have h₂ : |W i| ≤ |N| + (t + |N| * t) := by
    rw [show W i = N + (W i - N) by ring]
    exact (abs_add_le ..).trans (add_le_add le_rfl h₁)
  refine (estimate hν hS f Q Δ hz hr b (h.pos i) (hu i) (hv i)
    (L i) ht'.le hs' hi (hi'.trans (le_abs_self B))).trans_lt ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (mul_le_mul_of_nonneg_right h₁ (abs_nonneg B))).trans_lt he'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
