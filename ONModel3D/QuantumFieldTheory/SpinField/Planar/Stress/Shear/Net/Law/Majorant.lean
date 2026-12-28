module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Removal

/-! A fixed envelope controls a physical window and all six of its
velocities regardless of location, scale, frame or admissible height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor

def plateau : ContDiffBump (0 : Point 2) := ⟨1,2,by norm_num,by norm_num⟩

variable (W : Grid.Window) (k : ℝ) (hk : 1 ≤ k) (g : SpinGroup 3)
    (u : ℝ) (b : Option Axis)

def majorant : RealTest :=
  W.price k • plateau.hasCompactSupport.toSchwartzMap plateau.contDiff

include hk in
theorem majorant_window : Collision.Window (majorant W k) :=
  ⟨plateau.hasCompactSupport.smul_left (f := fun _ => W.price k),
    fun _ => mul_nonneg (W.price_pos hk).le plateau.nonneg⟩

theorem unit_bound (hu : u ∈ Set.Icc (1:ℝ) 2) (y : Point 2) :
    |unit W k hk g u b y| ≤ majorant W k y := by
  change |raw W k g u b y| ≤ W.price k * plateau y
  by_cases hy : raw W k g u b y = 0
  · rw [hy, abs_zero]
    exact mul_nonneg (W.price_pos hk).le plateau.nonneg
  have hb : y ∈ Metric.closedBall (0 : Point 2) plateau.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact raw_size W k hk g u b hy
  rw [plateau.one_of_mem_closedBall hb,mul_one,raw,abs_mul,abs_of_nonneg (by positivity)]
  have hs : Real.sqrt u ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,hu.2.trans (by norm_num)⟩)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
    (W.profile_bound hk b g _) (abs_nonneg _) (by positivity)

def bound (μ : FieldLaw 2) : ℝ := variance μ (majorant W k)

variable {μ : FieldLaw 2} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)} {Δ : ℝ}

theorem controlled (hm : RegularLaw μ) (hw : Reconstructs μ N J) (hd : Scales μ Δ)
    (hu : u ∈ Set.Icc (1:ℝ) 2) (i : Fin 2) (a : Spacing) (z : Point 2) :
    Controlled μ (Signal.rate (bound W k μ)) (max 2 (bound W k μ))
      (fun ω => ω (componentTest i (sample W k hk g u b Δ a z))) :=
  controlled_scaled hm hw hd (g := unit W k hk g u b) (compact_raw W k hk g u b)
    (majorant_window W k hk) (unit_bound W k hk g u b hu) i z a
    (sample_scaled W k hk g u b Δ a z)

theorem sample_support (Δ : ℝ) (a : Spacing) (z : Point 2) :
    tsupport ⇑(sample W k hk g u b Δ a z) ⊆ Metric.closedBall z a.val := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  change sample W k hk g u b Δ a z y ≠ 0 at hy
  rw [sample_apply] at hy
  have he := raw_size W k hk g u b (y := a.val⁻¹ • (y-z)) (right_ne_zero_of_mul hy)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr a.property).le,
    inv_mul_le_iff₀ a.property, mul_one] at he
  rwa [Metric.mem_closedBall,dist_eq_norm]

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
