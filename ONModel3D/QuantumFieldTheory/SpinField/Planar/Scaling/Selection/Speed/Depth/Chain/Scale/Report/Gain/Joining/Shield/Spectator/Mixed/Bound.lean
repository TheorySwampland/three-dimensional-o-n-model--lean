module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dominate the full magnetic Riemann sum on a compact box. An exterior coordinate has to be separated only when its contribution is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

open Stress.Fixed.Construction (dist_position_le)
open Letter.Period.Magnetic.Packing (distance nearest_le nearest_le_one nearest_link)
open Collision (cell rounded_dist)
variable {x : Config 2 n} {e : ℝ}

open Network.Eliminate.Origin.Cap.Traction.Window (wordAt)
variable {hν : IsFreeBoundaryState betaChi ν} {U : Set (Point 2)} {X Z : Observable}
    {M K : ℝ} {l : Fin n → Fin 2}

open Letter.Period.Magnetic.Packing (cube cube_nearest measurable_distance)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped ENNReal

open Network.Mobius.Table (Mesh Clean clean_monic monic clean_mul sample_mul sample_limit)
open Network.Eliminate.Origin.Cap.Traction.Window (grid weight weight_continuous weight_support
  weight_compact corner corner_near block_integral)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (integrate density)
variable {m : Mesh ν S p Q 1} {T : Network.Mobius.Table} {β : Block}


def spots (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (T : Network.Mobius.Table) (β : Block) (j : ℕ) (y : Config 2 β.n) : ℝ :=
  grid hν β (m.spacing j) ((Free.rounded m).read hν T j) (Collision.cell (m.spacing j) ∘ y)

theorem spots_measurable (j : ℕ) : Measurable (spots hν m T β j) :=
  (measurable_of_countable (grid hν β (m.spacing j) ((Free.rounded m).read hν T j))).comp
    (Current.Lattice.Contact.measurable_cells (m := β.n) (m.spacing j))

theorem domination (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O)
    (hM : 0 ≤ M) (h : Free.Replaced hν S p Q T U M)
    (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    ∃ F : Config 2 β.n → ℝ, Integrable F volume ∧
      ∀ᶠ j in atTop, ∀ᵐ y ∂volume, ‖spots hν m T β j y‖ ≤ F y := by
  obtain ⟨C,hC,hp⟩ := word_price (n := β.n) hν he he' ho hM
  obtain ⟨B,hB,hb'⟩ := (weight_compact hb).isBounded.exists_pos_norm_le
  obtain ⟨D,hD,hd⟩ := (weight_compact hb).image (weight_continuous β)
    |>.isBounded.exists_pos_norm_le
  let E := closedBall (0 : Config 2 β.n) (B+1)
  let Z := E.indicator majorant
  refine ⟨fun y => (D*C) * Z y,
    (majorant_compact (show 1 ≤ B+1 by linarith)).const_mul _,?_⟩
  have ha : Tendsto (fun i => (m.spacing i).val) atTop (𝓝 0) := m.vanishing
  filter_upwards [ha.eventually_le_const zero_lt_one,h (Free.rounded m)] with j hj hz
  filter_upwards [ae_injective_config β.n] with y hy
  let a := m.spacing j
  change ‖Network.Eliminate.Origin.Cap.Traction.Window.weight β (corner a y) * wordAt hν a ((Free.rounded m).read hν T j) β.l (Collision.cell a ∘ y)‖ ≤ _
  by_cases hzero : Network.Eliminate.Origin.Cap.Traction.Window.weight β (corner a y) = 0
  · rw [hzero,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg hD.le hC) (Set.indicator_nonneg
      (fun z _ => majorant_nonnegative z) _)
  have hcorner := subset_tsupport (Network.Eliminate.Origin.Cap.Traction.Window.weight β) (Function.mem_support.mpr hzero)
  have h₁ : y ∈ E := by
    refine mem_closedBall_zero_iff.mpr ?_
    have hh := norm_le_norm_sub_add y (corner a y)
    rw [← dist_eq_norm,dist_comm] at hh
    exact hh.trans (by linarith only [hb' _ hcorner,corner_near a y,show a.val ≤ 1 from hj])
  have h₂ (i) := hx i (weight_support hb hcorner i)
  have h₃ := hp a hj y hy h₂ ((Free.rounded m).read hν T j) hz β.l
  dsimp only [Z]
  rw [Set.indicator_of_mem h₁,norm_mul,mul_assoc]
  exact mul_le_mul (hd _ ⟨_,hcorner,rfl⟩) ((Real.norm_eq_abs _).trans_le h₃)
    (norm_nonneg _) hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
