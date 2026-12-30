module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Pass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The report tensor of one width on the lattice, tested by a product of
field values, converges to the tensor of the scaling law. The windows of
the product may move with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress (position)
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion)
open Stress.Fixed.Construction.Response (mesh)
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Divergence.Field (values Moderate measurable_values weak_table moderate_lp)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology InnerProductSpace

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {n : ℕ → ℕ}
    {a : Spacing} {c Δ M : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))

theorem sample_scale (c : ℝ) (g : SpinGroup 3) (u : ℝ) (b : Option Posterior.Axis) (y : Point 2) :
    Sensor.sample (Limit.window W c) k hk g u b Δ a y =
      Sensor.sample (Limit.window W (c * a.val^(Δ-3))) k hk g u b 3 a y := by
  ext v
  rw [Sensor.sample_apply,Sensor.sample_apply,sub_self,Real.rpow_zero,one_mul]
  simp only [Sensor.raw,Limit.profile]
  ring

theorem table_scale (c : ℝ) (x : Point 2) :
    Sensor.table (Limit.window W c) H k hk M Δ a x =
      Sensor.table (Limit.window W (c * a.val^(Δ-3))) H k hk M 3 a x := by
  funext t
  simp only [Sensor.table,sample_scale (Δ := Δ) W k hk c]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun u => law ν S z (mesh (n u))) μ)
    (hr : FirstZero.RegularLaw μ) (hw : Reconstructs μ N J) (hd : Scales μ Δ)
    (hc : Tendsto (fun u => Report.Mesh.conversion ν z (mesh (n u)) ((n u:ℝ)*a.val)) atTop
      (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)

include hν hS hn hl hr hw hd hc hg hM

/-- Fixed tests of polynomial growth. -/
theorem weak_tensor {L : Type} [Fintype L] (col : L → Fin 2) (g : L → RealTest)
    {v : ℕ → Site} {x : Point 2} (hv : Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 x))
    (hgc : ∀ l, HasCompactSupport ⇑(g l)) {h : (L → ℝ) → ℝ} (hh : Moderate h) (i j : Fin 3) :
    Tendsto (fun u => (n u:ℝ)^3 * ∫ σ, Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M (shiftSpin (v u) σ) i j *
        h (values col g ((z (mesh (n u))).val • S (mesh (n u)) σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, Report.tensor μ (Limit.window W c) H k hk M Δ a x i j ω * h (values col g ω)
        ∂μ.toMeasure)) := by
  let e := fun u => mesh (n u)
  let ℓ := fun u => (n u:ℝ)*a.val
  let D := Sensor.table (Limit.window W c) H k hk M Δ a x
  let f u σ := h (values col g ((z (e u)).val • S (e u) σ))
  let F u t := Report.Public.entry W ν H k (ℓ u) M i j t (v u)
  have he : Vanishing e := Response.mesh_vanishing.comp hn
  have hℓ : ∀ᶠ u in atTop, 4 ≤ ℓ u :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property).eventually_ge_atTop 4
  have ha : ∀ᶠ u in atTop, (e u).val * ℓ u = a.val := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [show (e u).val = _ from Response.mesh_val hu,inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨_,hx⟩ := (Sensor.design (Limit.window W c) H k hk a x hM hr hw hd).affine_plan (Grid.entry i j)
  obtain ⟨C,hC,hB⟩ := moderate_lp col g hν hS hl hgc hh
  let Z : Space μ := hC.toLp
  have hZ : Z =ᵐ[μ.toMeasure] fun ω => h (values col g ω) := MemLp.coeFn_toLp _
  have hhm (u) : Measurable (f u) :=
    (hh.1.measurable.comp (measurable_values col g)).comp (lattice_scaled hS z (e u)).1
  have hF : ∀ᶠ u in atTop, ∀ t, MemLp (F u t) 2 ν.toMeasure ∧ lpNorm (F u t) 2 ν.toMeasure ≤ _ :=
    hℓ.mono fun u hu t => Report.Public.entry_bound hν W H hg hu hM i j t (v u)
  have hG : ∀ᶠ u in atTop, ∀ _ : Grid.Net.Public H, MemLp (f u) 2 ν.toMeasure ∧
      lpNorm (f u) 2 ν.toMeasure ≤ C := hB.mono fun _ h _ => h
  have hpass := Report.Public.pass (F := F) (G := fun u _ => f u) (Grid.Net.law H).toMeasure
    (fun u => Report.Public.measurable_entry W ν H k (ℓ u) M i j (v u))
    (fun u => (hhm u).comp measurable_snd) hF hG
    (K := fun t _ => ⟪Stress.Shear.Net.Law.reading μ (D t) M (affine D (Grid.entry i j) t),Z⟫_ℝ)
    (fun t _ => by
      have h₁ := weak_table W H k hk col g hν hS hl he hℓ ha hc hg hM hv t
        (affine D (Grid.entry i j) t) hgc hh
      refine h₁.mono_right (congrArg 𝓝 ?_).le
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hx.reading_ae hr t,hZ] with ω h₃ h₄
      rw [Real.inner_apply,h₃,h₄]
      simp only [D,table_scale W H k hk c x])
  have hin := hx.inner_plan hr (Grid.Net.law H).toMeasure (Sensor.intensity k a) Z
  have hout : (∫ ω, Report.tensor μ (Limit.window W c) H k hk M Δ a x i j ω * h (values col g ω)
      ∂μ.toMeasure) = ⟪Report.tensor μ (Limit.window W c) H k hk M Δ a x i j,Z⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ] with ω h₄
    rw [Real.inner_apply,h₄]
  rw [hout,show ⟪Report.tensor μ (Limit.window W c) H k hk M Δ a x i j,Z⟫_ℝ = _ from hin]
  simp only [integral_const,probReal_univ,one_smul] at hpass
  refine (hpass.const_mul (Sensor.intensity k a)).congr' ?_
  filter_upwards [hℓ,ha,hn.eventually (eventually_gt_atTop 0)] with u h₁ h₂ h₃
  have h₅ : (∫ σ, Grid.Net.reading W ν H k (ℓ u) M (shiftSpin (v u) σ) i j * f u σ ∂ν.toMeasure) =
      ((k:ℝ)^3 * (ℓ u)⁻¹^3) * ∫ σ, (∫ t, F u t σ ∂(Grid.Net.law H).toMeasure) * f u σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    exact (congrArg (· * f u σ) (Report.Public.entry_eq hν W H hg h₁ hM i j (v u) σ)).trans (mul_assoc ..)
  refine Eq.trans ?_ (congrArg ((n u:ℝ)^3 * ·) h₅.symm)
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [Sensor.intensity,← h₂,show (e u).val = _ from Response.mesh_val h₃]
  rw [mul_inv,inv_inv]
  ring

/-- The tensor of the scaling law is the weak limit of the lattice tensor. -/
theorem reads : Reads ν S z μ n W H k a M
    fun x i j => Report.tensor μ (Limit.window W c) H k hk M Δ a x i j := by
  intro L _ col g v x hv hgc h hh i j
  exact weak_tensor W H k hk hν hS hn hl hr hw hd hc hg hM col g hv hgc hh i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
