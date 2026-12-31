module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Observation

/-! From the observed scalar reading to the reading with one sharp
magnetic point. The lattice limit is taken at a fixed smearing radius
before the continuum approximation is tightened. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction (Kernel)
open Planar.Stress Planar.Stress.Geometry
open Multiple.Expansion.Window
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit)
open Shear.Net.Window (radial radial_eq)
open Equator.Rigid (normalizedKernel)
open Insertion.Radial (flow)
open Dose.Leg
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {z : Point 2} {t : Spacing}
    {ν : Bond.State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {p : Ultrafilter ℕ}
    {X B : ℕ → Bond.Observable} {x : Read.space Q Δ}

def point (K : Kernel 2) (Δ : ℝ) (t : Spacing) (hz : radius z = 1/2) (x : Magnetic K Δ) :=
  flow (magneticExtension K) Δ (ratio t).val
    (((1/2:ℝ)^Δ)⁻¹ • Insert.action K Δ hz x)

theorem joint_limit (g : Geometry (normalizedKernel Q) Δ)
    (hx : Atomic.Observed ν hS f Q Δ hu p unit X x)
    (ht : 4 ≤ t.val) (w : Word) (hz : radius z = 1/2)
    {r : ℝ} (hr : r < 1/16) (b : Kelvin.Bump z r) :
    Tendsto (fun i => ∫ σ, (X i * Read.observation ν hS f Q Δ unit (Kelvin.atom b hz hr)
      (hu i)) σ * Read.observation ν hS f Q Δ t (Read.atom w) (hu i) σ ∂ν.toMeasure)
      (p : Filter ℕ) (𝓝 ⟪x,(joint Δ ht w hz hr b).vector
        (magneticExtension (normalizedKernel Q)) Δ⟫_ℝ) := by
  let a := joint Δ ht w hz hr b
  have ha := hx a
  dsimp only at ha
  rw [radial_eq g.conformal (show (Read.atom a).val.valid from a.valid)] at ha
  refine ha.congr fun i => ?_
  dsimp only [a]
  rw [observation_product]
  simp only [ContinuousMap.mul_apply,mul_assoc]

theorem sharp_limit (g : Geometry (normalizedKernel Q) Δ)
    (hx : Atomic.Observed ν hS f Q Δ hu p unit X x)
    (ht : 4 ≤ t.val) (w : Word) (hz : radius z = 1/2)
    (Y : ℕ → ℝ)
    (hY : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ r, 0 < r → r < δ →
      ∀ (hr : r < 1/16) (b : Kelvin.Bump z r), ∀ᶠ i in p,
      |(∫ σ, (X i * Read.observation ν hS f Q Δ unit (Kelvin.atom b hz hr) (hu i)) σ *
        Read.observation ν hS f Q Δ t (Read.atom w) (hu i) σ ∂ν.toMeasure) - Y i| < ε) :
    Tendsto Y (p : Filter ℕ) (𝓝 ⟪x,front (magneticExtension (normalizedKernel Q)) Δ
      w.l (narrow Δ t w) z⟫_ℝ) := by
  let G := magneticExtension (normalizedKernel Q)
  let v := front G Δ w.l (narrow Δ t w) z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' := half_pos (half_pos hε)
  have hi : ContinuousAt (fun y => ⟪x,y⟫_ℝ) v := (innerSL ℝ x).continuous.continuousAt
  obtain ⟨η,hη,hi'⟩ := Metric.continuousAt_iff.mp hi _ hε'
  obtain ⟨δ,hδ,hd⟩ := average g.conformal w.l (narrow_valid Δ ht w) (narrow_small Δ ht w) hz hη
  obtain ⟨a,ha,hb⟩ := hY _ (half_pos hε)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ (lt_min ha (by norm_num : (0:ℝ) < 1/16)))
  have hr₁ := (lt_min_iff.mp hr').1
  obtain ⟨hr₂,hr₃⟩ := lt_min_iff.mp (lt_min_iff.mp hr').2
  obtain ⟨b⟩ := Kelvin.Bump.exists z hr
  have hv : dist ⟪x,(joint Δ ht w hz hr₃ b).vector G Δ⟫_ℝ ⟪x,v⟫_ℝ < ε/2/2 :=
    hi' (hd r hr₁ hr₃ b)
  have hm := Metric.tendsto_nhds.mp (joint_limit g hx ht w hz hr₃ b) _ hε'
  filter_upwards [hb r hr hr₂ hr₃ b,hm] with i hi₁ hi₂
  rw [← Real.dist_eq,dist_comm] at hi₁
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add hi₁ ?_).trans_eq (add_halves ε))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hi₂ hv).trans_eq (add_halves _))

variable {μ : Crossing.Spectrum}

theorem lift (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
    (hw : NonGaussian.Pairing.WordBound Q) (hr : r.K = normalizedKernel Q)
    (hx : Atomic.Observed ν hS f Q Δ hu p unit X x)
    (ht : 4 ≤ t.val) (hz : radius z = 1/2)
    (hB : ∀ w : Word, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ a, 0 < a → a < δ →
      ∀ (ha : a < 1/16) (b : Kelvin.Bump z a), ∀ᶠ i in p,
      |(∫ σ, (X i * Read.observation ν hS f Q Δ unit (Kelvin.atom b hz ha) (hu i)) σ *
          Read.observation ν hS f Q Δ t (Read.atom w) (hu i) σ ∂ν.toMeasure) -
        Kelvin.normal Δ * (∫ σ, (X i * B i) σ *
          Read.observation ν hS f Q Δ t (Read.atom w) (hu i) σ ∂ν.toMeasure)| < ε) :
    Atomic.Observed ν hS f Q Δ hu p t (fun i => X i * B i)
      ((Kelvin.normal Δ)⁻¹ • point (normalizedKernel Q) Δ t hz x) := by
  intro w
  have ha := narrow_action r g hw ht w hz
  rw [hr] at ha g
  have hv := sharp_limit g hx ht w hz _ (hB w)
  rw [ha x] at hv
  dsimp only
  rw [radial_eq g.conformal (show (Read.atom w).val.valid from w.valid),real_inner_smul_left]
  refine (hv.const_mul (Kelvin.normal Δ)⁻¹).congr fun i => ?_
  exact inv_mul_cancel_left₀ (Kelvin.normal_pos Δ).ne' _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
