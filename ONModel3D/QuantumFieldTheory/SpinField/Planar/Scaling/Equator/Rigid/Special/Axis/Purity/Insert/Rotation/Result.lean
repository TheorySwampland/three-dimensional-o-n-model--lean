module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare each turned entry with the signed canonical tensor. A
zero low-energy projection costs a positive power of the width on
the fixed observation wall, independently of the sampling choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (Templates SpinTwo scaled scaled_ball seed_compare)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Critical.Interaction (Scales)
open Selection.Network.Mobius (Inner)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)


namespace Rotation

local notation "H" => Hilbert hν (nested_le U hW) g.tends


private theorem base : Traction.View hν g.F g.p X.system X.tensor X.table X.step X.M X.δ 1 0 := by
  have hf := (Equator.Orbit.fixed_iff_scales hν g.raw g.probe g.cluster).mpr ⟨X.Δ,X.scales⟩
  have hd := (Equator.Law.dimension_coarse hν g.raw g.probe ⟨g.cluster,hf⟩).1
  rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster X.scales] at hd
  refine ⟨g.raw,g.probe,hf,g.cluster,X.scales,by linarith only [hd],one_pos,X.stress,X.templates,⟨?_⟩⟩
  intro B _
  refine ⟨1,le_rfl,?_⟩
  intro n v q C Z h _ hc
  simp only [LinearMap.zero_apply,abs_zero,one_pow,one_mul]
  exact Finset.prod_nonneg fun i _ => (hc i).nonneg g.cluster (h.size i).le

theorem transfer (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ → ℕ → Location → Site} (hρ : ∀ e > 0, g.Follows (ρ e))
    {V : H →L[ℂ] H} (hV : Tendsto (fun e => g.op hW (ρ e)
      (Traction.scaled X.Δ e (X.table (π j) (π i))) a b) (𝓝[>] (0:ℝ)) (𝓝 V)) :
    Tendsto (fun e => g.op hW (ρ e) (turned (Traction.scaled X.Δ e (X.table i j))) a b)
      (𝓝[>] (0:ℝ)) (𝓝 ((sign i * sign j) • V)) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  let c := sign i * sign j
  let Z := turned (X.table i j) - c • X.table (π j) (π i)
  have hZ : Z ∈ Clean (Inner 0 unit) :=
    Submodule.sub_mem _ (turned_clean (Traction.template_clean X.templates i j))
      (Submodule.smul_mem _ c (Traction.template_clean X.templates (π j) (π i)))
  obtain ⟨A,δ,hδ,hp⟩ := (base X).zero_price hL hZ (low X i j)
  obtain ⟨C,_,hc⟩ := g.op_norm hW
  have hl : Tendsto (fun e : ℝ => C*(A*e^δ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul A).const_mul C
    rwa [Real.zero_rpow hδ.ne',mul_zero,mul_zero] at h
  refine (hV.const_smul c).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  have he' : 2*e < L := by linarith only [he.2]
  have hu : unit ≤ 1 := by unfold unit; norm_num
  have hd : e*unit ≤ L := (mul_le_of_le_one_right he.1.le hu).trans (by linarith only [he.2,hL])
  have hY := scaled_ball X.templates (π j) (π i) he.1 he'
  have hx : turned (Traction.scaled X.Δ e (X.table i j)) ∈ Clean (ball 0 L) := by
    rw [turned_scaled]
    exact clean_mono (Traction.inner_unit_ball hd)
      (Traction.clean_scaled he.1 (turned_clean (Traction.template_clean X.templates i j)))
  have heq : Traction.scaled X.Δ e Z =
      turned (Traction.scaled X.Δ e (X.table i j)) - c • Traction.scaled X.Δ e (X.table (π j) (π i)) := by
    rw [turned_scaled]
    simp only [Z,Traction.scaled,map_sub,map_smul,smul_sub,smul_comm _ c]
  have hh := hc (hρ e he.1) hL (clean_mono (Traction.inner_unit_ball hd)
    (Traction.clean_scaled he.1 hZ)) h₁ h₂ (hp e he.1 he')
  rw [heq,g.op_sub hW (hρ e he.1) hL.le hx (Submodule.smul_mem _ c hY) h₁ h₂,
    g.op_smul hW (hρ e he.1) hL.le hY h₁ h₂,Complex.coe_smul] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh

theorem converges (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ V : H →L[ℂ] H, ∀ ρ : ℝ → ℕ → Location → Site, (∀ e > 0, g.Follows (ρ e)) →
      Tendsto (fun e => g.op hW (ρ e) (turned (Traction.scaled X.Δ e (X.table i j))) a b)
        (𝓝[>] (0:ℝ)) (𝓝 V) := by
  obtain ⟨V,hV⟩ := unturned hW X (π j) (π i) ha hb
  exact ⟨_,fun ρ hρ => transfer hW X i j ha hb hρ (hV ρ hρ)⟩

theorem time (j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ → ℕ → Location → Site} (hρ : ∀ e > 0, g.Follows (ρ e)) :
    Tendsto (fun e => g.op hW (ρ e) (turned (Traction.scaled X.Δ e (X.table 2 j))) a b)
      (𝓝[>] (0:ℝ)) (𝓝 ((sign 2 * sign j) • X.value hW (π j) a b)) := by
  refine transfer hW X 2 j ha hb hρ ?_
  rw [show π 2 = 0 from Equiv.swap_apply_right 0 2]
  exact X.vary hW (π j) ha hb hρ

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
