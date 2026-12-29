module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Cost
import Mathlib.Tactic.Ring

/-! The report tensor at one positive width, as square-integrable field
functionals at an arbitrary cluster law. No scale invariance is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Collision (State)
open Pair.Physical (localWindow ordinary)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology InnerProductSpace

/-- One entry of the report tensor of width ε and cutoff M at the point x. -/
def entry (Q : FieldLaw 2) (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (M : ℝ)
    (ε : Spacing) (x : Point 2) (i j : Fin 3) : Space Q :=
  Report.tensor Q (localWindow W Q ε.val) H k hk M 3 ε x i j

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M)

theorem entry_symm (ε : Spacing) (x : Point 2) (i j : Fin 3) :
    entry Q W H k hk M ε x i j = entry Q W H k hk M ε x j i := Report.symmetric ..

include hν hS hp hn hl hQ hM

theorem design (ε : Spacing) (x : Point 2) :
    Design Q (Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x) x (203*ε.val*M)
      (Signal.rate (cap W k)) (max 2 (cap W k)) M where
  measurable := Sensor.measurable_table _ _ _ _ _ _ _ _
  valid t := {
    rate := Signal.rate_pos _
    bound := one_le_two.trans (le_max_left ..)
    signal u := control hν hS hp hn hl hQ W k hk t.2.1 (H.range _ _) none u.2 ε _
    velocity i b j := control hν hS hp hn hl hQ W k hk t.2.1 (H.range _ _) (some b) j ε _ }
  supported := Sensor.supported _ H k hk M 3 ε x hM
  scale := hM
  origin t := by
    simp only [Sensor.table,Table.scalar,Grid.Net.origin,Grid.Net.relative,
      show Grid.embed 0 = 0 by ext; simp [Grid.embed],smul_zero,Grid.turn_zero]
  colored _ := Table.colored_scalar _ _ _ _

/-- The functional depends on the field in a small ball, and its norm is
at most a fixed power of the inverse width. -/
theorem entry_local (ε : Spacing) (x : Point 2) (i j : Fin 3) :
    entry Q W H k hk M ε x i j ∈ localSpace Q x (203*ε.val*M) ∧
      ‖entry Q W H k hk M ε x i j‖ ≤
        (Sensor.factor k (Signal.rate (cap W k)) (max 2 (cap W k)) * 360) * ε.val⁻¹^3 * M^24 := by
  have h := design hν hS hp hn hl hQ W H k hk hM ε x
  have hr := FirstZero.cluster_regular hν hS hp hQ
  have hv := h.affine_bound (C := 2) two_pos.le (Grid.entry_bound i j)
  obtain ⟨h₁,h₂⟩ := hv.local_plan hr (Grid.Net.law H).toMeasure (Sensor.intensity k ε)
  refine ⟨h₁,h₂.trans ?_⟩
  have h₃ := Sensor.layer_cost hk (Signal.rate_pos (cap W k)) (one_le_two.trans (le_max_left 2 (cap W k)))
    hM (by norm_num : (0:ℝ) ≤ 360) ε 0
  simp only [pow_zero,mul_one] at h₃
  rw [show (180:ℝ)*2 = 360 by norm_num]
  exact h₃

theorem entry_trace (ε : Spacing) (x : Point 2) : ∑ i, entry Q W H k hk M ε x i i = 0 := by
  have h := design hν hS hp hn hl hQ W H k hk hM ε x
  have hr := FirstZero.cluster_regular hν hS hp hQ
  let L := h.affineHom hr (Grid.Net.law H).toMeasure (Sensor.intensity k ε)
  change (∑ i, L (Grid.entry i i)) = 0
  rw [← map_sum,Report.entry_sum,map_zero]

theorem entry_inner (ε : Spacing) (x y : Point 2) (i j l m : Fin 3) :
    ⟪entry Q W H k hk M ε x i j,entry Q W H k hk M ε y l m⟫_ℝ =
      ordinary Q (localWindow W Q ε.val) H k hk M ε x y i j l m := by
  have hr := FirstZero.cluster_regular hν hS hp hQ
  obtain ⟨_,hx⟩ := (design hν hS hp hn hl hQ W H k hk hM ε x).affine_plan (Grid.entry i j)
  obtain ⟨_,hy⟩ := (design hν hS hp hn hl hQ W H k hk hM ε y).affine_plan (Grid.entry l m)
  dsimp only [entry,Report.tensor,affinePlan,ordinary]
  rw [hx.inner_plan hr]
  conv_rhs => rw [sq,mul_assoc,← integral_const_mul]
  refine congrArg (Sensor.intensity k ε * ·) (integral_congr_ae (ae_of_all _ fun t => ?_))
  dsimp only
  rw [real_inner_comm,hy.inner_plan hr]
  refine congrArg (Sensor.intensity k ε * ·) (integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [real_inner_comm]
  symm
  apply Report.Public.continuum_inner
  intro b
  cases b
  · exact hx.reading_ae hr t
  · exact hy.reading_ae hr u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
