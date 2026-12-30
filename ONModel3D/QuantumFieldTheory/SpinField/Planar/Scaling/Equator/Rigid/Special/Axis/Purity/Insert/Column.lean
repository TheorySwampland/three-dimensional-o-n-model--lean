module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mark
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The column of energy and momentum densities. Between positive heat
factors the magnetic tables converge in operator norm as their scale goes to
zero, and the limiting operators have growth of order three. -/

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
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

/-- A tensor of spin two with a template at every length scale. -/
structure Column (g : Grid hν U t) where
  Δ : ℝ
  scales : Scales g.Q Δ
  system : System g.Q Δ
  tensor : Family (Primary (magneticExtension (normalizedKernel g.Q)) Δ 3)
  stress : Traction.Stress system tensor
  spin : SpinTwo (magneticExtension (normalizedKernel g.Q)) Δ (fun i j => (tensor i j).val)
  table : Fin 3 → Fin 3 → Table
  step : ℝ
  M : ℝ
  δ : ℝ
  templates : Templates hν g.F g.p system tensor table step M δ

namespace Column

variable {g : Grid hν U t} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

/-- The column indexed by time, in Euclidean conventions. -/
def entry (k : Fin 3) (e : ℝ) : Table := scaled X.Δ e (X.table k 0)

theorem clean (k : Fin 3) {e L : ℝ} (he : 0 < e) (hL : 2*e < L) :
    X.entry k e ∈ Clean (ball 0 L) := scaled_ball X.templates k 0 he hL

/-- The Euclidean operator before the limit of the scales. -/
def approx (k : Fin 3) (a b e : ℝ) : H →L[ℂ] H := g.op hW g.cell (X.entry k e) a b

/-- The limiting operator of a column entry. -/
def value (k : Fin 3) (a b : ℝ) : H →L[ℂ] H :=
  limUnder (𝓝[>] (0:ℝ)) (X.approx hW k a b)

theorem of_scales (g : Grid hν U t) {Δ : ℝ} (hs : Scales g.Q Δ) (s : System g.Q Δ) :
    Nonempty (Column g) := by
  obtain ⟨T,hT,hspin⟩ := Traction.exists_stress_of_scales hν g.raw g.probe g.cluster hs s
  obtain ⟨Z,d,M,δ,h⟩ := Traction.exists_templates_of_scales hν g.raw g.probe g.cluster hs s hT
  exact ⟨⟨Δ,hs,s,T,hT,hspin,Z,d,M,δ,h⟩⟩

theorem converges (k : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (X.approx hW k a b) (𝓝[>] (0:ℝ)) (𝓝 (X.value hW k a b)) := by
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
  refine ⟨X.approx hW k a b '' Set.Ioc 0 r,image_mem_map (Ioc_mem_nhdsGT hr.1),?_⟩
  rintro _ ⟨e,he,rfl⟩ _ ⟨e',he',rfl⟩
  have hZ := X.clean k he.1 (show 2*e < L by linarith only [he.2,hr.2])
  have hY := X.clean k he'.1 (show 2*e' < L by linarith only [he'.2,hr.2])
  rw [dist_eq_norm,approx,approx,← g.op_sub hW g.follows_cell hL.le hZ hY h₁ h₂]
  exact (h g.follows_cell hL (Submodule.sub_mem _ hZ hY) h₁ h₂
    (hc e e' he.1 he.2 he'.1 he'.2 (.inr (k,0)))).trans_lt (by
      rw [mul_div_cancel₀ _ hC.ne']
      exact half_lt_self hε)

theorem norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 3) {L a b : ℝ}, 0 < L → L ≤ a → L ≤ b →
      ‖X.value hW k a b‖ ≤ C*L^(-(3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := g.op_norm hW
  have hM := X.templates.size.2.2.1
  refine ⟨C*X.M*32^(3:ℝ),by positivity,fun k {L a b} hL ha hb => ?_⟩
  refine le_of_tendsto (X.converges hW k (hL.trans_le ha) (hL.trans_le hb)).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < L/64 by positivity)] with e he
  have h₀ : 2*e < L/32 := by linarith only [he.2]
  refine (h g.follows_cell (by positivity : 0 < L/32) (X.clean k he.1 h₀)
    (show 16*(L/32) < a by linarith only [ha,hL]) (show 16*(L/32) < b by linarith only [hb,hL])
    (X.templates.price k 0 e he.1 _ h₀)).trans_eq ?_
  rw [Real.div_rpow hL.le (by norm_num),Real.rpow_neg hL.le,div_div_eq_mul_div]
  ring

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
