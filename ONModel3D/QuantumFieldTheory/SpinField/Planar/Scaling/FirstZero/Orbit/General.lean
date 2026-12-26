module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! A two-sided return with a general two-point function. Both
returns compare the auxiliary price with the actual reading on
every fixed enlarged annulus. Only the latter normalizes the limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision NonGaussian Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (Gauge Control homogeneous factor factor_pos)
open Collision.Pole (tip tip_ne_zero)
open scoped Topology

structure SampleAt (ν : State) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
    (Γ : Gauge) (U : Tail) : Prop extends Snapshot ν S z μ U where
  control : Control ν z Γ
  along : (U.val : Filter ℕ) ≤ Γ.net
  pair : ∀ {x y : Point 2}, x ≠ y → Γ.kernel x y = reading μ 1 x y
  first : unitReading μ 1 = 1

def Priced (Γ : Gauge) (L : Filter ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in L, Γ.rate r ≤ C * Γ.radial (B*r)

structure SelectedAt (ν : State) (S : LatticeFamily) (z : UnitFn)
    (μ : FieldLaw 2) (Γ : Gauge) (q : Cycle) : Prop extends SampleAt ν S z μ Γ q.main where
  strict : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant μ e f < 0
  inner : ReturnsWith q.main ν z μ Γ.radial (q.radial : Filter ℝ)
  outer : ReturnsWith q.main ν z μ Γ.radial q.far
  inward : Priced Γ (q.radial : Filter ℝ)
  outward : Priced Γ q.far
  distant : Tendsto Γ.radial atTop (𝓝 0)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Gauge} {Δ : ℝ} {U : Tail} {q : Cycle}

theorem Sample.general (h : Sample ν S z μ Δ U) :
    SampleAt ν S z μ (homogeneous Δ) U := by
  refine ⟨h.snapshot,h.toRegular.control h.grid,U.property,?_,h.unit_one⟩
  intro x y hxy
  exact (joint_pair h hxy).symm.trans (joint_pair_sep h.snapshot hxy)

theorem SampleAt.joint_pair (h : SampleAt ν S z μ Γ U) {x y : Point 2} (hxy : x ≠ y) :
    joint U ν z [x] [y] = Γ.kernel x y :=
  (joint_pair_sep h.toSnapshot hxy).trans (h.pair hxy).symm

theorem SampleAt.tip (h : SampleAt ν S z μ Γ U) :
    Γ.kernel 0 Pole.tip = 1 := (h.pair tip_ne_zero.symm).trans h.first

theorem SampleAt.unit (h : SampleAt ν S z μ Γ U) : Γ.radial 1 = 1 := by
  have ht := h.tip
  unfold Ring.Gauge.kernel at ht
  have he : Critical.Interaction.radius (0-Pole.tip) = 1 := by
    rw [zero_sub]
    simp [Critical.Interaction.radius,Pole.tip_coord]
  rwa [he] at ht

theorem SampleAt.stage (h : SampleAt ν S z μ Γ U) :
    Tendsto Prod.snd (Orbit.stage U : Filter Cloud.Stage) Γ.net :=
  ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right h.along

theorem homogeneous_priced {L : Filter ℝ} (Δ : ℝ) (hl : ∀ᶠ r in L, 0 < r) :
    Priced (homogeneous Δ) L := by
  intro B hb
  let C := max 256 (factor Δ B)⁻¹
  refine ⟨C, le_max_left ..,?_⟩
  filter_upwards [hl] with r hr
  change factor Δ r ≤ C * factor Δ (B*r)
  rw [Ring.factor_mul Δ hb hr,← mul_assoc]
  exact le_mul_of_one_le_left (factor_pos Δ hr).le
    ((inv_le_iff_one_le_mul₀ (factor_pos Δ hb)).mp (le_max_right ..))

theorem Selected.general (h : Selected ν S z μ Δ q) :
    SelectedAt ν S z μ (homogeneous Δ) q := by
  refine ⟨h.toSample.general,h.strict,h.inner,h.outer,homogeneous_priced Δ q.radial_pos,
    homogeneous_priced Δ ((eventually_gt_atTop 0).filter_mono q.far_le),?_⟩
  exact tendsto_rpow_neg_atTop (by linarith only [h.lower] : 0 < 2*Δ) |>.congr fun r => by
    change _ = r^(-2*Δ)
    rw [neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
