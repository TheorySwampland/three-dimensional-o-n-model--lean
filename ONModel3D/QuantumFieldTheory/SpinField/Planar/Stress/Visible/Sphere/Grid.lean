module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar

/-! Sample the magnetic words on reciprocal integer meshes. The plane
is chosen after rounding its doubled height, so the microscopic
reflection may be a site mirror or a bond mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

def level (ρ : ℝ) (k : ℕ) : ℤ := (⌊ρ * k⌋₊ : ℕ)

def sites (k : ℕ) (a : PlaneWord ρ) : Fin a.length → Site :=
  meshSite (k-1) ∘ a.point

def sample (z : Spacing → Spacing) (k : ℕ) (a : PlaneWord ρ) : Observable :=
  spinWord z (mesh k) a.label (sites k a)

def Below (t : ℤ) (X : Observable) : Prop :=
  IsBoundedObservable X ∧ ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 2 * x 0 ≤ t} ∧ DependsOn X A

def mirrorSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℤ)
    (X : Observable) : ℝ :=
  ∫ σ, X σ * X (σ ∘ axisReflection 0 t) ∂ν.toMeasure

theorem sites_limit (a : PlaneWord ρ) :
    Tendsto (fun k => position (mesh k) ∘ sites k a) atTop (𝓝 a.point) :=
  (tendsto_meshConfig a.point).comp (tendsto_sub_atTop_nat 1)

theorem level_limit (hρ : 0 < ρ) :
    Tendsto (fun k => (mesh k).val * (level ρ k : ℝ)) atTop (𝓝 ρ) := by
  refine ((tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [level, Int.cast_natCast, mesh_val hk, ← div_eq_inv_mul]
  rfl

theorem sites_above (hρ : 0 < ρ) (a : PlaneWord ρ) :
    ∀ᶠ k in atTop, ∀ i, level ρ k ≤ 2 * sites k a i 0 := by
  refine eventually_all.mpr fun i => ?_
  have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (sites_limit a) i) 0
  have hi := (level_limit hρ).eventually_lt (hh.const_mul 2)
    (by linarith only [a.above i])
  filter_upwards [hi] with k hk
  change (mesh k).val * (level ρ k : ℝ) < 2 * ((mesh k).val * (sites k a i 0 : ℝ)) at hk
  rw [mul_left_comm (2 : ℝ)] at hk
  exact_mod_cast ((mul_lt_mul_iff_right₀ (mesh k).property).mp hk).le

theorem position_mirror (b : Spacing) (t : ℤ) (x : Site) :
    position b (axisReflection 0 t x) = planeMirror (b.val * t) (position b x) := by
  change _ = Mirror.frame.mulVec _ + _ • axisTime
  funext i
  rw [Pi.add_apply, Mirror.frame_mulVec]
  by_cases hi : i = 0
  · subst i
    simp [position, axisReflection]
    ring
  · simp [hi, axisReflection, position, axisTime, axis]

theorem mirror_sites_limit (hρ : 0 < ρ) (a : PlaneWord ρ) :
    Tendsto (fun k => position (mesh k) ∘ (axisReflection 0 (level ρ k) ∘ sites k a))
      atTop (𝓝 (planeMirror ρ ∘ a.point)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hp := tendsto_pi_nhds.mp (sites_limit a) i
  have hh := (Mirror.frame_continuous.continuousAt.tendsto.comp hp).add
    ((level_limit hρ).smul_const axisTime)
  simp only [Function.comp_apply, position_mirror]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
