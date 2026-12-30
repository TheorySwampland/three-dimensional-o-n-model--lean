module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sampling sites may vary with the scale. Each table avoids the
origin, so at a sufficiently smaller scale a single grid can realize the
first table and the canonical sample of the second. -/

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

theorem Grid.op_congr (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {π ϖ : ℕ → Location → Site} {Z Y : Table} (h : ∀ i, g.read π Z i = g.read ϖ Y i) (a b : ℝ) :
    g.op hW π Z a b = g.op hW ϖ Y a b := by
  unfold op
  congr 1
  funext i
  exact sandwich_congr hν _ _ _ _ (h i)

namespace Column

theorem table_clean (k : Fin 3) : X.table k 0 ∈ Clean (Inner 0 unit) :=
  clean_mono (inner_mono (by linarith only [unit_pos])) (X.templates.clean k 0)

private theorem avoids (k : Fin 3) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ X.entry k e ∈ Clean ((ball 0 d)ᶜ) := by
  have h : X.entry k e ∈ Clean (Inner 0 (e*unit)) := Traction.clean_scaled he (X.table_clean k)
  obtain ⟨V,hV,hZ⟩ := clean_finite h
  have h₀ : 0 ∈ (V : Set Location)ᶜ := fun h => (hV h).1 rfl
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (V.finite_toSet.isClosed.isOpen_compl.mem_nhds h₀)
  have hs : (V : Set Location) ⊆ (ball 0 d)ᶜ := fun _ hx hv => hb hv hx
  exact ⟨d,hd,clean_mono hs hZ⟩

/-- Arbitrary consistent samples have the same limit as the canonical one. -/
theorem vary (k : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {π : ℝ → ℕ → Location → Site} (hπ : ∀ e, 0 < e → g.Follows (π e)) :
    Tendsto (fun e => g.op hW (π e) (X.entry k e) a b) (𝓝[>] (0:ℝ))
      (𝓝 (X.value hW k a b)) := by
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
  have hZ := X.clean k he.1 (show 2*e < L by linarith only [he.2,hr.2])
  obtain ⟨d,hd,hzd⟩ := X.avoids k he.1
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (((tendsto_const_nhds (x := g.op hW (π e) (X.entry k e) a b)).sub
    (X.converges hW k ha hb)).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1,Ioo_mem_nhdsGT (half_pos hd)] with u hu hu'
  have hY := X.clean k hu.1 (show 2*u < L by linarith only [hu.2,hr.2])
  have hyd := X.clean k hu.1 (show 2*u < d by linarith only [hu'.2])
  obtain ⟨χ,hχ,hz,hy⟩ := g.combine (hπ e he.1) g.follows_cell hzd hyd
    (Set.disjoint_left.mpr fun _ hn hm => hn hm)
  change ‖g.op hW (π e) (X.entry k e) a b - g.op hW g.cell (X.entry k u) a b‖ ≤ _
  rw [← g.op_congr hW hz,← g.op_congr hW hy,← g.op_sub hW hχ hL.le hZ hY h₁ h₂]
  exact (h hχ hL (Submodule.sub_mem _ hZ hY) h₁ h₂
    (hc e u he.1 he.2 hu.1 hu.2 (.inr (k,0)))).trans_eq (mul_div_cancel₀ _ hC.ne')

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
