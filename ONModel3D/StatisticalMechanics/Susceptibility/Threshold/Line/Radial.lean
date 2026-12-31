module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel

/-! A gap at just the extracted law supplies the dyadic channel.
Project the backward orbit to centered singlets before using the gap.
The heat operator commutes with this orthogonal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Radial

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress Planar.Stress.Insertion.Radial
open Planar.Stress.Geometry Planar.Stress.Insertion
open Dose.Leg (Magnetic)
open Uniqueness.Rank.Radial
open Angular.Level (front centered centered_cut centered_flow)
open Infrared.Correlation (tick tick_add tick_unit)
open scoped InnerProductSpace

variable {K : Kernel 2} {Δ d a ρ : ℝ} {e : Magnetic K Δ}

def gain (d a : ℝ) : ℝ := (2:ℝ)^((a-d)/2)

theorem gain_gt (h : d < a) : 1 < gain d a :=
  Real.one_lt_rpow one_lt_two (half_pos (sub_pos.mpr h))

theorem gap (h : d < a) : (tick 1)^a * (gain d a * (2:ℝ)^d) < 1 := by
  rw [tick, pow_one, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), gain, ← Real.rpow_add two_pos,
    inv_mul_lt_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_one]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

variable (p : Angular.Profile K Δ)

include p in
/-- A vector perpendicular to the first singlet is perpendicular to
the whole low band. Its low-band cutoff remains in the centered sector. -/
theorem kill_cut (h : front K Δ a = ℝ ∙ e) {x : Magnetic K Δ}
    (hx : x ∈ centered K Δ) (ho : ⟪x,e⟫_ℝ = 0) :
    x ∈ (Band (magneticExtension K) Δ a)ᗮ := by
  let z := Infrared.Energy.cut p.geometry.conformal p.geometry.bounded a x
  have hz : z ∈ front K Δ a := centered_cut p a hx
  have hv := Infrared.Energy.cut_perp p.geometry.conformal p.geometry.bounded a x
  have he : ⟪z,x⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho z (h ▸ hz)
  have hh : ⟪z,x-z⟫_ℝ = 0 := hv z hz.2
  rw [inner_sub_right,he,zero_sub,neg_eq_zero,inner_self_eq_zero] at hh
  change x - z ∈ (Band (magneticExtension K) Δ a)ᗮ at hv
  rwa [hh,sub_zero] at hv

/-- The extra power can be chosen after the outer primary is known. -/
def channel (h : front K Δ a = ℝ ∙ e) (hd : 0 ≤ d) (ha : d < a)
    (he : Eigen (magneticExtension K) Δ d e) (hu : ‖e‖ = 1) :
    Channel ((2:ℝ)^d) (gain d a) where
  F := Magnetic K Δ
  T := flow (magneticExtension K) Δ (tick 1)
  e := e
  unit := hu
  sector := centered K Δ
  first := by
    rw [he _ (tick_unit 1),tick,pow_one,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
  symmetric := flow_symm p.geometry.conformal p.geometry.bounded (tick_unit 1)
  r := (tick 1)^a
  nonneg := Real.rpow_nonneg (tick_unit 1).1.le _
  gap := gap ha
  contract := fun _ hx ho => Planar.Stress.Multiple.Expansion.orthogonal_decay
    p.geometry.conformal p.geometry.bounded (hd.trans ha.le) (tick_unit 1) (kill_cut p h hx ho)

include p in
theorem project_flow (x : Magnetic K Δ) :
    flow (magneticExtension K) Δ (tick 1) ((centered K Δ).starProjection x) =
    (centered K Δ).starProjection (flow (magneticExtension K) Δ (tick 1) x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (centered_flow p _ (tick_unit 1) _ ((centered K Δ).starProjection_apply_mem x))
  intro y hy
  rw [← map_sub, flow_symm p.geometry.conformal p.geometry.bounded (tick_unit 1)]
  exact (centered K Δ).starProjection_inner_eq_zero x _ (centered_flow p _ (tick_unit 1) y hy)

def orbit (Z : ℝ → Magnetic K Δ) (m : ℕ) : Magnetic K Δ :=
  (centered K Δ).starProjection (Z (tick m))

theorem orbit_zero {Z : ℝ → Magnetic K Δ} (hz : Z 1 ∈ centered K Δ) :
    orbit Z 0 = Z 1 := by
  rw [orbit, tick, pow_zero, inv_one, Submodule.starProjection_eq_self_iff.mpr hz]

theorem orbit_le (Z : ℝ → Magnetic K Δ) (m : ℕ) :
    ‖orbit Z m‖ ≤ ‖Z (tick m)‖ :=
  (centered K Δ).norm_starProjection_apply_le _

theorem compatible (h : front K Δ a = ℝ ∙ e) (hd : 0 ≤ d) (ha : d < a)
    (he : Eigen (magneticExtension K) Δ d e) (hu : ‖e‖ = 1)
    {Z : ℝ → Magnetic K Δ} (hz : Backward (magneticExtension K) Δ ρ Z) :
    (channel p h hd ha he hu).Compatible (orbit Z) := by
  refine ⟨fun m => (centered K Δ).starProjection_apply_mem _,fun m => ?_⟩
  change flow _ _ (tick 1) ((centered K Δ).starProjection (Z (tick (m+1)))) = _
  rw [project_flow p, Nat.add_comm m 1,tick_add,hz.agrees _ _ (tick_unit _) (tick_unit _)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Radial
end
