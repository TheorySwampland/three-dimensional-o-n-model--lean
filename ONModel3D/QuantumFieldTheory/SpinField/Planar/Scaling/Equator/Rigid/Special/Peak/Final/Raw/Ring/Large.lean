module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For curvature at least one the profile length is exactly one.
The sole curvature dependence in the bound is the reciprocal
of the physical width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Raw.Radial (Data)
open Peak (Sample)

variable {δ C₀ n : ℝ} {z : Sample}

open Raw.Radial (budget total)
open Raw.Radial.Data (rate)

theorem rate_large {σ : ℝ} (hσ : 1 ≤ σ) (C K a : ℝ) :
    rate σ C K a = constant 1 C K * (a^2 * σ^(1/2:ℝ)) := by
  have hh : 1 ≤ √σ := by simpa using Real.sqrt_le_sqrt hσ
  have hp := one_pos.trans_le hh
  have hw : Source.Gate.width σ = (√σ)⁻¹ := min_eq_right (inv_le_one_of_one_le₀ hh)
  have hs : Profile.span σ = 1 := by
    rw [Profile.span,hw,inv_mul_cancel₀ hp.ne',inv_one]
  rw [Raw.Radial.Data.rate,Raw.Radial.total,hs,hw,inv_inv,← Real.sqrt_eq_rpow,constant,one_pow]
  ring

def Large (s : Scene hν hS hp) (r : Rates) (γ : ℝ) :=
  ∃ U : Set (FieldLaw 2), IsOpen U ∧ s.F ⊆ U ∧
    ∃ C ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z, s.Valid z →
      (∀ t ∈ Icc z.L z.R, series ν S p t ∈ U) → N ≤ z.depth → z.ν ≤ ξ →
      ∀ t ∈ Ioc (0:ℝ) 1,
        let x := γ*s.depth z.L z.R z.j
        ∀ σ ∈ Icc (1:ℝ) (exp x), |s.diff r z.L z.R z.j t σ| ≤ C*(s.size z^2*σ^(1/2:ℝ))

theorem large (h : Prepared s 0) : s.Uniform (Large s) := by
  obtain ⟨δ,hδ,C₀,h₀,U,hu,hf,h⟩ := h
  obtain ⟨D,hD,hd⟩ := Data.bound
  refine ⟨δ,hδ,C₀,h₀,?_⟩
  intro r hr
  obtain ⟨C,hC,K,hK,ε,hε,h⟩ := h r hr
  obtain ⟨N,ξ,hξ,h⟩ := h 0
  filter_upwards [(eventually_lt_nhds hr.annulus.1).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with γ hγ
  refine ⟨U,hu,hf,max 1 (D*constant 1 C K),le_max_left ..,N,ξ,hξ,?_⟩
  intro z hz ho hN hξ t ht x σ hσ
  obtain ⟨hm,h⟩ := h z hz ho hN hξ
  have ha : 0 ≤ s.depth z.L z.R z.j := nonneg_of_mul_nonneg_right hm hr.annulus.1
  have hb : x ≤ angularDepth s r z := mul_le_mul_of_nonneg_right hγ.le ha
  obtain ⟨hv,hw⟩ := h t ⟨ht.1.le,ht.2⟩ σ
    ⟨(exp_le_one_iff.mpr (neg_nonpos.mpr hm)).trans hσ.1,hσ.2.trans (exp_le_exp.mpr hb)⟩
      _ (exp_pos (-(s.depth z.L z.R z.j)))
  have he := hd hv hC hK hε hw
  change _ ≤ D * rate σ C K (s.size z) at he
  rw [rate_large hσ.1,← mul_assoc] at he
  have hp := one_pos.trans_le hσ.1
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
