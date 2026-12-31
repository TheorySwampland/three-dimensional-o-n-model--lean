module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All nine unturned tensor entries have a common limit for arbitrary
consistent samples. The result is stated for all indices so that the
turned template can later be compared at the same sampling sites. -/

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

def cellValue (i j : Fin 3) (a b : ℝ) : H →L[ℂ] H :=
  limUnder (𝓝[>] (0:ℝ)) fun e => g.op hW g.cell (scaled X.Δ e (X.table i j)) a b

theorem cell_limit (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto ((fun e => g.op hW g.cell (scaled X.Δ e (X.table i j)) a b)) (𝓝[>] (0:ℝ)) (𝓝 (cellValue hW X i j a b)) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  obtain ⟨C,hC,h⟩ := g.op_norm hW
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp
    (Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩))
  obtain ⟨r,hr,hc⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioo 0 (L/2) from
    Ioo_mem_nhdsGT (half_pos hL)).and
    (seed_compare X.templates g.raw g.probe g.cluster hL (div_pos (half_pos hε) hC))).exists
  refine ⟨(fun e => g.op hW g.cell (scaled X.Δ e (X.table i j)) a b) '' Set.Ioc 0 r,image_mem_map (Ioc_mem_nhdsGT hr.1),?_⟩
  rintro _ ⟨e,he,rfl⟩ _ ⟨e',he',rfl⟩
  have hZ := scaled_ball X.templates i j he.1 (show 2*e < L by linarith only [he.2,hr.2])
  have hY := scaled_ball X.templates i j he'.1 (show 2*e' < L by linarith only [he'.2,hr.2])
  rw [dist_eq_norm,← g.op_sub hW g.follows_cell hL.le hZ hY h₁ h₂]
  exact (h g.follows_cell hL (Submodule.sub_mem _ hZ hY) h₁ h₂
    (hc e e' he.1 he.2 he'.1 he'.2 (.inr (i,j)))).trans_lt (by
      rw [mul_div_cancel₀ _ hC.ne']
      exact half_lt_self hε)

private theorem avoids (i j : Fin 3) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ scaled X.Δ e (X.table i j) ∈ Clean ((ball 0 d)ᶜ) := by
  have h : scaled X.Δ e (X.table i j) ∈ Clean (Inner 0 (e*unit)) := Traction.clean_scaled he (clean_mono (inner_mono (by linarith only [unit_pos])) (X.templates.clean i j))
  obtain ⟨V,hV,hZ⟩ := clean_finite h
  have h₀ : 0 ∈ (V : Set Location)ᶜ := fun h => (hV h).1 rfl
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (V.finite_toSet.isClosed.isOpen_compl.mem_nhds h₀)
  have hs : (V : Set Location) ⊆ (ball 0 d)ᶜ := fun _ hx hv => hb hv hx
  exact ⟨d,hd,clean_mono hs hZ⟩

/-- Arbitrary consistent samples have the same limit as the canonical one. -/
theorem vary (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {π : ℝ → ℕ → Location → Site} (hπ : ∀ e, 0 < e → g.Follows (π e)) :
    Tendsto (fun e => g.op hW (π e) (scaled X.Δ e (X.table i j)) a b) (𝓝[>] (0:ℝ))
      (𝓝 (cellValue hW X i j a b)) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  obtain ⟨C,hC,h⟩ := g.op_norm hW
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hc⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioo 0 (L/2) from
    Ioo_mem_nhdsGT (half_pos hL)).and
    (seed_compare X.templates g.raw g.probe g.cluster hL (div_pos (half_pos hε) hC))).exists
  filter_upwards [Ioc_mem_nhdsGT hr.1] with e he
  have hZ := scaled_ball X.templates i j he.1 (show 2*e < L by linarith only [he.2,hr.2])
  obtain ⟨d,hd,hzd⟩ := avoids X i j he.1
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (((tendsto_const_nhds (x := g.op hW (π e) (scaled X.Δ e (X.table i j)) a b)).sub
    (cell_limit hW X i j ha hb)).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1,Ioo_mem_nhdsGT (half_pos hd)] with u hu hu'
  have hY := scaled_ball X.templates i j hu.1 (show 2*u < L by linarith only [hu.2,hr.2])
  have hyd := scaled_ball X.templates i j hu.1 (show 2*u < d by linarith only [hu'.2])
  obtain ⟨χ,hχ,hz,hy⟩ := g.combine (hπ e he.1) g.follows_cell hzd hyd
    (Set.disjoint_left.mpr fun _ hn hm => hn hm)
  change ‖g.op hW (π e) (scaled X.Δ e (X.table i j)) a b - g.op hW g.cell (scaled X.Δ u (X.table i j)) a b‖ ≤ _
  rw [← g.op_congr hW hz,← g.op_congr hW hy,← g.op_sub hW hχ hL.le hZ hY h₁ h₂]
  exact (h hχ hL (Submodule.sub_mem _ hZ hY) h₁ h₂
    (hc e u he.1 he.2 hu.1 hu.2 (.inr (i,j)))).trans_eq (mul_div_cancel₀ _ hC.ne')


theorem unturned (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ V : H →L[ℂ] H, ∀ ρ : ℝ → ℕ → Location → Site, (∀ e > 0, g.Follows (ρ e)) →
      Tendsto (fun e => g.op hW (ρ e) (scaled X.Δ e (X.table i j)) a b) (𝓝[>] (0:ℝ)) (𝓝 V) :=
  ⟨cellValue hW X i j a b,fun _ hρ => vary hW X i j ha hb hρ⟩

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
