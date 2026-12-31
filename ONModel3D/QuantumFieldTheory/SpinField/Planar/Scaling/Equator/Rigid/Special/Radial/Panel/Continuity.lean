module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Away from each face we can freeze the central cell and
absorb the remaining heat into the two translated vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Axis.Purity.Insert.Rotation (sign π cellValue)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g)

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ =>
  Equator.Loop.Time.Light.Plane.time hν (nested_le u hW) g.tends ((a:ℂ)*Complex.I))

private theorem heat_continuous (x : H) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (fun b => κ b x) a := by
  have h := plane_clock hν hW g.tends
  have hc := (h.derivative _ (half_pos ha) _ (h.regular _ (half_pos ha) x)).continuousAt
  have he : ContinuousAt (fun b => κ (b-a/2) (κ (a/2) x)) a := by
    have h₀ : ContinuousAt (fun b : ℝ => b-a/2) a := continuousAt_id.sub continuousAt_const
    refine ContinuousAt.comp (f := fun b => b-a/2) (g := fun b => κ b (κ (a/2) x)) ?_ h₀
    rwa [show a-a/2 = a/2 by ring]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a/2 < a by linarith)] with b hb
  rw [← mul_apply_eq_comp,← h.add _ _ (sub_nonneg.mpr hb.le) (half_pos ha).le,
    sub_add_cancel]

private def side (a τ : ℝ) (z : ℂ) (x : H) : H := R (0,-z) (κ (a-τ) x)

private theorem continuous_side (x : H) (f : ℝ → ℝ) (hf : Continuous f)
    {τ a : ℝ} (ha : a < f τ) (z : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => side hW (g := g) (f p.1) a p.2 x) (τ,z) := by
  have h₁ : Continuous fun p : ℝ × ℂ => ((0:ℝ),-p.2) := continuous_const.prodMk continuous_snd.neg
  have h₂ : ContinuousAt (fun p : ℝ × ℂ => κ (f p.1-a) x) (τ,z) :=
    (heat_continuous (g := g) hW x (sub_pos.mpr ha)).comp
      (x := (τ,z)) (g := fun b => κ b x) (f := fun p : ℝ × ℂ => f p.1-a)
      ((hf.comp continuous_fst).sub continuous_const).continuousAt
  exact (travel_shift _).joint.continuousAt.comp (h₁.continuousAt.prodMk h₂)

private theorem split (x w : H) (i j : Fin 3) (z : ℂ) {a b L : ℝ} (t : ℝ)
    (hL : 0 < L) (ha : L < a) (hb : L < b) :
    Opening.element hW K i j (point t z) a b w x =
    ⟪side hW (g := g) a L z w,((sign i * sign j) • cellValue hW K (π j) (π i) L L)
      (side hW (g := g) b L z x)⟫_ℂ := by
  have h₁ := (Inversion.cell_heat hW K (π j) (π i) hL (hL.trans hb)
    (sub_nonneg.mpr ha.le)).1
  have h₂ := (Inversion.cell_heat hW K (π j) (π i) hL hL (sub_nonneg.mpr hb.le)).2
  rw [sub_add_cancel] at h₁ h₂
  unfold Opening.element side
  rw [show Opening.lateral (point t z) = z by rfl,← h₁,← h₂,
    ← plane_commute hν hW g.tends _ (sub_nonneg.mpr ha.le),
    ← plane_commute hν hW g.tends _ (sub_nonneg.mpr hb.le),
    plane_symm hν hW g.tends _ (sub_pos.mpr ha)]
  simp only [_root_.smul_apply,mul_apply_eq_comp,ContinuousLinearMap.map_smul_of_tower]

theorem continuous_element (w x : H) (i j : Fin 3) (f a b : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    {τ : ℝ} (h₁ : 0 < a τ) (h₂ : 0 < b τ) (z : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ =>
      Opening.element hW K i j (point (f p.1) p.2) (a p.1) (b p.1) w x) (τ,z) := by
  let L := min (a τ) (b τ) / 2
  have hL : 0 < L := half_pos (lt_min h₁ h₂)
  have hl : L < a τ := (half_lt_self (lt_min h₁ h₂)).trans_le (min_le_left ..)
  have hr : L < b τ := (half_lt_self (lt_min h₁ h₂)).trans_le (min_le_right ..)
  let B := (sign i * sign j) • cellValue hW K (π j) (π i) L L
  refine ((continuous_side (g := g) hW w a ha hl z).inner (𝕜 := ℂ)
    (B.continuous.continuousAt.comp (continuous_side (g := g) hW x b hb hr z))).congr_of_eventuallyEq ?_
  filter_upwards [(ha.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hl),
    (hb.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr)] with p hp hq
  exact split hW K x w i j p.2 _ hL hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
