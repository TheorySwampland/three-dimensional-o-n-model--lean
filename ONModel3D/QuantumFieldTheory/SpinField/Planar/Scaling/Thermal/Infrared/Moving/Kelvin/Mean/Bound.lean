module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Major
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mode
import Mathlib.Tactic.Positivity

/-! A common Wick bound for both the ordinary and inverted lattice
tables. The factor allowed on each leg is independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Probe Angle mean scalar gap)
open Angular.Response (domain cost major)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {D : Set (Point 2)} {α C B Δ : ℝ} {a b : Spacing} {ν π : Bond.State}
    {ξ : Probe}

def Scaled (ν : Bond.State) (α C : ℝ) (a b : Spacing) : Prop :=
  ∀ x y : Point 2, x ≠ y → b.val * b.val * twoPoint ν (tile a x - tile a y) ≤ C * gap α x y

def bare (a b : Spacing) : Probe where
  site := tile a
  measurable := measurable_translationSite a
  unit _ := b.val
  nonneg _ := b.property.le
  continuous _ _ := continuousAt_const

theorem bare_eq (a b : Spacing) (q : Fin n → Bool) :
    (bare a b).mode q = plain a b q := by
  funext z
  simp only [Lattice.Probe.mode,Lattice.Probe.multiplier,bare,Fin.prod_const,plain]

structure Bound (ν : Bond.State) (D : Set (Point 2)) (α C B : ℝ) (b : Spacing) (ξ : Probe) :
    Prop where
  pos : 0 ≤ B
  weight : ∀ x ∈ D, ξ.unit x ≤ B * b.val
  pair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
    b.val * b.val * twoPoint ν (ξ.site x - ξ.site y) ≤ C * gap α x y

theorem Scaled.bare_bound (h : Scaled ν α C a b) (D : Set (Point 2)) :
    Bound ν D α C 1 b (bare a b) :=
  ⟨zero_le_one,fun _ _ => (one_mul _).symm.le,fun x _ y _ => h x y⟩

theorem mass_bound (hD : IsCompact D) (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1) (Δ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ D, mass Δ (inversion z) ≤ B := by
  have hc : ContinuousOn (fun z => mass Δ (inversion z)) D := by
    intro z hz
    have hn := (hd z hz).1
    exact ((continuous_radius.continuousAt.comp (Stress.Insertion.Radial.inv_continuousAt hn)).rpow_const
      (Or.inl (radius_pos (Stress.Insertion.Radial.inv_ne hn)).ne')).continuousWithinAt
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hc
  exact ⟨max 0 B,le_max_left ..,fun z hz =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hB z hz).trans (le_max_right ..)))⟩

theorem Scaled.probe_bound (h : Scaled ν α C a b)
    (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1) (hl : 0 < α) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hb : ∀ z ∈ D, mass Δ (inversion z) ≤ B) :
    Bound ν D α C B b (Response.probe Δ unit a b) := by
  refine ⟨hB,fun x hx => ?_,fun x hx y hy hxy => ?_⟩
  · rw [Response.unit,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x hx) b.property.le
  rw [Response.site,Response.site,show unit.val = 1 from rfl,one_smul,one_smul]
  refine (h _ _ (Stress.Insertion.Radial.inv_injective.ne hxy)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC)
  obtain ⟨hn,hr⟩ := hd x hx
  obtain ⟨hn',hr'⟩ := hd y hy
  have hp := radius_pos (sub_ne_zero.mpr hxy)
  refine Real.rpow_le_rpow_of_nonpos hp ?_ (neg_nonpos.mpr hl.le)
  have he : radius (inversion x - inversion y) = radius (x-y) / (radius x * radius y) :=
    UniqueCFT.radius_sub_inversion hn hn'
  rw [he]
  exact le_div_self hp.le (mul_pos (radius_pos hn) (radius_pos hn'))
    ((mul_le_of_le_one_left (radius_pos hn').le hr.le).trans hr'.le)

theorem measurable_mode (ξ : Probe) (q : Fin n → Bool) :
    StronglyMeasurable (ξ.mode q) := by
  have hs : Measurable (fun z : Config 2 n => ξ.site ∘ z) :=
    Measurable.of_eval fun i => ξ.measurable.comp (measurable_pi_apply i)
  have hm : Measurable ξ.unit := measurable_of_continuousOn_compl_singleton 0
    fun x hx => (ξ.continuous x hx).continuousWithinAt
  have hp : Measurable (fun z : Config 2 n => ξ.multiplier z) :=
    Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  exact hp.stronglyMeasurable.smul ((StronglyMeasurable.of_discrete
    (f := fun x : Fin n → Site => Lattice.test (charge q x))).comp_measurable hs)

theorem Bound.multiplier (h : Bound ν D α C B b ξ) {z : Config 2 n}
    (hz : ∀ i, z i ∈ D) : ξ.multiplier z ≤ B^n * b.val^n := by
  rw [← mul_pow,← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ξ.nonneg _) fun i _ => h.weight _ (hz i)

theorem Bound.mem (h : Bound ν D α C B b ξ) (hD : IsCompact D) (q : Fin n → Bool) :
    MemLp (ξ.mode q) 2 (domain D n) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  refine MemLp.of_bound (measurable_mode ξ q).aestronglyMeasurable (B^n * b.val^n) ?_
  filter_upwards [Quadrature.inside hD n] with z hz
  rw [Lattice.Probe.mode,norm_smul,Real.norm_of_nonneg (ξ.multiplier_positive z)]
  exact (mul_le_of_le_one_right (ξ.multiplier_positive z) (Lattice.test_norm _)).trans
    (h.multiplier hz)

theorem Bound.major (h : Bound ν D α C B b ξ) (hν : Length.Return.Active ν)
    (q : Fin n → Bool) {z : Config 2 n} (hi : Function.Injective z)
    (hz : ∀ i, z i ∈ D) :
    |mean ν (ξ.mode q z)| ≤ B^n * major α C q z := by
  have hu := Response.major_bound hν b.property.le z (ξ.site ∘ z)
    (fun i j hij => h.pair _ (hz i) _ (hz j) (hi.ne hij)) q
  rw [Fintype.card_fin] at hu
  rw [Lattice.Probe.mode,← Lattice.scalar_apply,map_smul,Lattice.scalar_apply,
    Lattice.mean_test,smul_eq_mul,abs_of_nonneg (mul_nonneg (ξ.multiplier_positive z)
      (hν.corr_nonneg _))]
  refine (mul_le_mul_of_nonneg_right (h.multiplier hz) (hν.corr_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg h.pos _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
