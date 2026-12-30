module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation to the disk of radius two. Its pulled source has
strength equal to the rescaled hemisphere strength at the circle
and a fixed axisymmetric profile in the bulk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory Real Metric Set
open Equator.Loop.Time
open NonGaussian (betaChi)
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open Inversion (denominator denominator_pos)
open Loop.Source (strength)
open Stress.Geometry (interaction_radius radius_smul)
open Strong (dilated dilated_reads dilated_upper scale_fieldSource)
open scoped Topology

private theorem transport {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {x y Ω : H} {u : Motion H}
    (hM : conjugate u M = N) (hx : u x = y) (hΩ : u Ω = Ω) :
    relative M (expect x) (expect Ω) = relative N (expect y) (expect Ω) := by
  let e : ↥M ≃ ↥N := Equiv.subtypeEquiv u.conjStarAlgEquiv.toEquiv (fun a => by
    change a ∈ M ↔ u.conjStarAlgEquiv a ∈ N
    rw [← hM,mem_conjugate,StarAlgEquiv.symm_apply_apply])
  have he (a : M) : (e a).val = u.conjStarAlgEquiv a.val := rfl
  have hf {x y : H} (hy : u x = y) (a : H →L[ℂ] H) :
      expect y (u.conjStarAlgEquiv a) = expect x a := by
    rw [← hy,expect_apply,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]
  have hs : score M (expect x) (expect Ω) = score N (expect y) (expect Ω) := by
    funext s
    rw [score,score]
    refine e.iSup_congr fun a => ?_
    rw [he,← map_star,← map_mul,← map_mul,hf hx,hf hx,hf hΩ]
  rw [relative,relative,hs]

variable {θ : ℝ}

private theorem factors (hθ : θ ∈ Ioo 0 π) :
    sin θ * (tan (θ/2))⁻¹ = 1+cos θ ∧ sin θ * tan (θ/2) = 1-cos θ := by
  have hs := sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith only [hθ.1,hθ.2])
  have hc := cos_pos_of_mem_Ioo (x := θ/2) ⟨by linarith only [hθ.1,hθ.2],by linarith only [hθ.2]⟩
  have h₁ : sin θ = 2 * sin (θ/2) * cos (θ/2) := by rw [← sin_two_mul,mul_div_cancel₀ _ two_ne_zero]
  have h₂ : cos θ = 2 * cos (θ/2)^2 - 1 := by rw [← cos_two_mul,mul_div_cancel₀ _ two_ne_zero]
  rw [tan_eq_sin_div_cos,h₁,h₂]
  constructor <;> field_simp <;> linarith only [sin_sq_add_cos_sq (θ/2)]

theorem scale_denominator (hθ : θ ∈ Ioo 0 π) (x : Point 2) :
    denominator x * (1+cos θ * axis x) =
      sin θ * ((tan (θ/2))⁻¹ * denominator (tan (θ/2) • x)) := by
  obtain ⟨h₁,h₂⟩ := factors hθ
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith only [hθ.2])
  have hd : radius (tan (θ/2) • x) = tan (θ/2) * radius x := by
    simp only [interaction_radius,radius_smul ht.le]
  rw [axis,mul_add,mul_one,mul_left_comm _ (cos θ),mul_div_cancel₀ _ (denominator_pos x).ne',
    denominator,denominator,hd]
  calc
    _ = (1+cos θ) + (1-cos θ) * (radius x ^ 2 / 4) := by ring
    _ = _ := by rw [← h₁,← h₂]; field_simp

theorem scaled_cap (hθ : θ ∈ Ioo 0 π) (Δ T : ℝ) :
    dilated Δ (tan (θ/2))⁻¹ (fun x => T * Sphere.weight (3-Δ) x) =
      radial (3-Δ) (strength (1/(3-Δ)) T θ) (cap (3-Δ) (cos θ)) := by
  funext x
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith only [hθ.2])
  have hk : 0 < 1+cos θ * axis x := by
    apply pos_of_mul_pos_right _ (denominator_pos x).le
    rw [scale_denominator hθ]
    exact mul_pos hs (mul_pos (inv_pos.mpr ht) (denominator_pos _))
  rw [dilated,inv_inv,radial,source,Function.comp_apply,cap,strength,one_div,inv_inv]
  change (tan (θ/2))⁻¹^(Δ-3) * (T * denominator (tan (θ/2) • x)^(-(3-Δ))) =
    T * sin θ ^ (3-Δ) * denominator x ^ (-(3-Δ)) * (1+cos θ * axis x)^(-(3-Δ))
  rw [← mul_assoc,show Δ-3 = -(3-Δ) by ring,mul_comm _ T,mul_assoc,
    ← mul_rpow (inv_pos.mpr ht).le (denominator_pos _).le,mul_assoc _ (denominator x ^ _),
    ← mul_rpow (denominator_pos x).le hk.le,scale_denominator hθ,
    mul_rpow hs.le (mul_pos (inv_pos.mpr ht) (denominator_pos _)).le,
    rpow_neg hs.le]
  have hne := (rpow_pos_of_pos hs (3-Δ)).ne'
  field_simp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π₀ : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π₀ G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem disk_cost (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (K : Kinematics P₀) (hD : DiskLaw P₀) (hY : Rays P₀)
    {T : ℝ} (hT : 0 < T) (hθ : θ ∈ Ioo 0 π) :
    excess P₀ (Sphere.vector r hν hS hp ha hl hd hu (nested_le U hv) ht he)
      (Sphere.freeEnergy hν hS hp hQ hd) Δ T θ =
    charge (Sphere.freeEnergy hν hS hp hQ hd) Δ T θ -
      cost (Sphere.calibrate hν hS hp hQ hd).2.1 P₀ j₀
        (radial (3-Δ) (strength (1/(3-Δ)) T θ) (cap (3-Δ) (cos θ))) := by
  have hδ := prepare_dimension hν hS hp hQ hd
  have h := Sphere.calibrate hν hS hp hQ hd
  have ht' := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith only [hθ.2])
  have hs := inv_pos.mpr ht'
  obtain ⟨u,hΩ,hj,hu'⟩ := Disk.physical_dilation r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hs
  have hd' := hu' _ (mul_pos two_pos ht')
  rw [mul_left_comm,inv_mul_cancel₀ ht'.ne',mul_one] at hd'
  have hx := spherical_reads h.2.1 h.1 hT.le
  have hf := Upper.spherical (3-Δ) hT.le
  have hmx := hx.exp_mem hδ h.2.2 hf hT
  have hy := dilated_reads hs hd h.1 hT.le hf hx
  have hg := dilated_upper hs (by linarith only [hδ.2] : Δ ≤ 3) hT.le hf
  have hmy := hy.exp_mem hδ h.2.2 hg
    (mul_pos (Real.rpow_pos_of_pos (hs.trans_le (le_max_left _ _)) _) hT)
  have hv' : u (j₀ (fieldSource hmx)) = j₀ (fieldSource hmy) := by
    rw [hj,scale_fieldSource hs hd hmx hmy]
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hmx] at hv'
  rw [excess,charge,cost,← scaled_cap hθ,vector_eq h.1 hy hmy]
  exact congrArg (_ - ·) (transport hd' hv' hΩ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
