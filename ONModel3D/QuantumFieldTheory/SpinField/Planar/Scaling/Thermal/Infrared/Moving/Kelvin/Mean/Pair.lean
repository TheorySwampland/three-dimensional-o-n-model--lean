module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Bound
import NonzeroQFT.AngularVolume

/-! A signed cosine product on two copies of a configuration has one
square-integrable majorant on the product domain. The comparison law
may depend on both the mesh and the finite region of observation. -/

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

theorem distinct (hD : IsCompact D) (n : ℕ) :
    ∀ᵐ z ∂domain D n, Function.Injective z ∧ ∀ i, z i ∈ D := by
  have h : ∀ᵐ z ∂domain D n, Function.Injective z := by
    rw [domain,Quadrature.law,← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae (ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config n)
  exact h.and (Quadrature.inside hD n)

theorem major_on (hD : IsCompact D) (hl : 0 < α) (hu : α < 3/2) (C B : ℝ)
    (q : Fin n → Bool) :
    ∃ H : Config 2 n → ℝ, MemLp H 2 (domain D n) ∧
      ∀ {ν b ξ}, Bound ν D α C B b ξ → Length.Return.Active ν →
        ∀ᵐ z ∂domain D n, |mean ν (ξ.mode q z)| ≤ H z := by
  refine ⟨fun z => B^n * major α C q z,
    (Response.major_mem hD hl hu C q).const_mul (B^n),?_⟩
  intro ν b ξ h hν
  exact (distinct hD n).mono fun _ hz => h.major hν q hz.1 hz.2

def Compares (π ν : Bond.State) (ξ : Probe) (D : Set (Point 2)) (m : ℕ) : Prop :=
  ∀ (q : Fin m → Bool) (z : Config 2 m), (∀ i, z i ∈ D) →
    |mean π (ξ.mode q z)| ≤ mean ν (ξ.mode q z)

theorem compares_self (hν : Length.Return.Active ν) (ξ : Probe) (D : Set (Point 2)) (m : ℕ) :
    Compares ν ν ξ D m := by
  intro q z _
  apply (abs_of_nonneg _).le
  rw [Lattice.Probe.mode,← Lattice.scalar_apply,map_smul,Lattice.scalar_apply,
    Lattice.mean_test,smul_eq_mul]
  exact mul_nonneg (ξ.multiplier_positive z) (hν.corr_nonneg _)

def mixed (π : Bond.State) (ξ : Probe) (q : Fin n → Bool)
    (z : Config 2 n × Config 2 n) : ℝ :=
  |mean π (ξ.mode q z.1 * ξ.mode q z.2)|

private theorem mixed_bound (h : Bound ν D α C B b ξ) (hν : Length.Return.Active ν)
    (hπ : Compares π ν ξ D (n+n)) (q : Fin n → Bool)
    (z : Config 2 n × Config 2 n) (hi : Function.Injective (Fin.append z.1 z.2))
    (hz : ∀ i, Fin.append z.1 z.2 i ∈ D) :
    mixed π ξ q z ≤ (1/2 : ℝ) * (B^(n+n) * major α C (Fin.append q q) (Fin.append z.1 z.2) +
      B^(n+n) * major α C (Fin.append q (fun i => !(q i))) (Fin.append z.1 z.2)) := by
  have hm (p : Fin (n+n) → Bool) :
      |mean π (ξ.mode p (Fin.append z.1 z.2))| ≤
      B^(n+n) * major α C p (Fin.append z.1 z.2) :=
    (hπ p _ hz).trans ((le_abs_self _).trans (h.major hν p hi hz))
  rw [mixed,Lattice.Probe.times,← Lattice.scalar_apply,map_smul,map_add,
    Lattice.scalar_apply,Lattice.scalar_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num :
      (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (hm _) (hm _))) (by norm_num)

private theorem mixed_measurable (π : Bond.State) (ξ : Probe) (q : Fin n → Bool) :
    StronglyMeasurable (mixed π ξ q) := by
  have ht := measurable_mode ξ q
  unfold mixed
  simp only [← Real.norm_eq_abs]
  exact ((scalar π).continuous.comp_stronglyMeasurable
    ((ht.comp_measurable measurable_fst).mul (ht.comp_measurable measurable_snd))).norm

theorem major_pair (hD : IsCompact D) (hl : 0 < α) (hu : α < 3/2) (C B : ℝ)
    (q : Fin n → Bool) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {ν π b ξ}, Bound ν D α C B b ξ → Length.Return.Active ν →
      Compares π ν ξ D (n+n) →
      MemLp (mixed π ξ q) 2 ((domain D n).prod (domain D n)) ∧
        cost ((domain D n).prod (domain D n)) (mixed π ξ q) ≤ J^2 := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let P := (domain D n).prod (domain D n)
  let append := fun z : Config 2 n × Config 2 n => Fin.append z.1 z.2
  let F (p : Fin (n+n) → Bool) := fun z => B^(n+n) * major α C p (append z)
  let H := fun z => (1/2 : ℝ) * (F (Fin.append q q) z + F (Fin.append q (fun i => !(q i))) z)
  have hp := Response.append (volume.restrict D) n n
  have he (p : Fin (n+n) → Bool) : MemLp (F p) 2 P :=
    ((Response.major_mem hD hl hu C p).comp_measurePreserving hp).const_mul (B^(n+n))
  have hm : MemLp H 2 P := ((he _).add (he _)).const_mul _
  refine ⟨Real.sqrt (cost P H),Real.sqrt_nonneg _,?_⟩
  intro ν π b ξ h hν hπ
  have hh : ∀ᵐ z ∂P, mixed π ξ q z ≤ H z :=
    (hp.quasiMeasurePreserving.ae (distinct hD (n+n))).mono fun z hz =>
      mixed_bound h hν hπ q z hz.1 hz.2
  have hx (z) : 0 ≤ mixed π ξ q z := abs_nonneg _
  have hi : MemLp (mixed π ξ q) 2 P := hm.mono'
    (mixed_measurable _ _ _).aestronglyMeasurable
      (hh.mono fun z hz => (Real.norm_of_nonneg (hx z)).le.trans hz)
  refine ⟨hi,?_⟩
  rw [Real.sq_sqrt (Response.cost_nonneg ..)]
  exact integral_mono_ae hi.integrable_sq hm.integrable_sq (hh.mono fun z hz =>
    pow_le_pow_left₀ (hx z) hz 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
