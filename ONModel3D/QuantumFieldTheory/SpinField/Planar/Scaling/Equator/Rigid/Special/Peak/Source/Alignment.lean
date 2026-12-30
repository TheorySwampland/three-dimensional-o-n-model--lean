module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lift
import Mathlib.Tactic.Linarith

/-! The primitive defect disappears on every positive plane.
Consequently the selected divergence has the same strong reading
as minus one third of the scalar gradient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Real Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.WallGate (cost_inner)
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile (Primitive)
open WallFilter (grad borel_add borel_smul)
open Thermal.Exclusion.Detection.Mixing (borel borel_norm)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open scoped Topology

variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B t : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℕ → Fin 3 → Observable} {A : ℕ → Observable}
    {i : Fin 3} {T : Template b} {u : Filter ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : Current.BoundedTwist)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, Primitive ν (V n) (exp (z n).j) (atStep E (z n)) c B
      (z n).ν (Sample.size E (z n)) (A n))
    (hV : ∀ n, V n i = T.X (z n).j)
    (hu : u ≤ atTop) (ht : 0 < t)
include hν h₀ hz hd hv hc hp hV hu ht

theorem gradient_compare {q : ℕ → ℕ}
    (hq : Tendsto (fun n => (q n : ℝ) / terminal (z n).j) u (𝓝 t)) :
    Tendsto (fun n => dist (borel (q n) ((Sample.size E (z n))⁻¹ • T.X (z n).j))
      (-(1 / 3 : ℝ) • borel (q n) (grad (exp (z n).j) (stepReading E z A n) i))) u (𝓝 0) := by
  let r := t / 16
  have hr : 0 < r := by unfold r; positivity
  have hj : Tendsto (fun n => ((z n).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun n => (hz n).depth_le) hd).mono_left hu
  have hn := tendsto_terminal.comp hj
  have ha : Tendsto (fun n => ((8 * initial r (z n).j : ℕ) : ℝ) / terminal (z n).j)
      u (𝓝 (8 * r)) := by
    simpa only [initial, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      using (radius_limit hn hr).const_mul 8
  have hq' := (time_order hn ha hq (by unfold r; linarith only [ht])).1
  obtain ⟨D, hD, hcost⟩ := cost_inner h₀
  have hsmall := ((defect_price hz hd hv hc hp i hr).mono_left hu).const_mul D
  rw [mul_zero] at hsmall
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsmall
  filter_upwards [hq', hj.eventually T.bounded, hj.eventually (T.localize r hr),
    ((tendsto_initial hr).comp hj).eventually_ge_atTop 2,
    hp.filter_mono hu, (wallRatio_mem hz hd hc hr).filter_mono hu]
    with n hq₁ hX hs hr₂ hp₁ hm
  change 2 ≤ initial r (z n).j at hr₂
  have hr₃ : 2 ≤ r * terminal (z n).j := by
    exact_mod_cast (Nat.le_floor_iff (show 0 ≤ r * terminal (z n).j by positivity)).mp hr₂
  have ha₁ := hp₁.reading _ hm
  rw [wallRatio_scale] at ha₁
  have ha₂ := ha₁.smul (Sample.size E (z n))⁻¹
  have hgr := ((ha₂.grad hν (by positivity) (exp (z n).j) i).mono
    (show r * terminal (z n).j / 2 + 1 ≤ r * terminal (z n).j by linarith only [hr₃]))
  have hg : WallFilter.Reading ν (r * terminal (z n).j)
      (grad (exp (z n).j) (stepReading E z A n) i) := hgr
  have he : defect E z V A i n = (Sample.size E (z n))⁻¹ • T.X (z n).j +
      (1 / 3 : ℝ) • grad (exp (z n).j) (stepReading E z A n) i := by
    rw [defect_eq, stepReading, hV]
  have hY := hX.smul (Sample.size E (z n))⁻¹
  have hG := hg.smul (1 / 3)
  have hD₁ : IsBoundedObservable (defect E z V A i n) := he.symm ▸ hY.add hG.bounded
  have hD₂ : DependsOn (defect E z V A i n) (box (initial r (z n).j) : Set Site) := by
    rw [he]
    exact fun _ _ h => congrArg₂ (· + ·)
      (congrArg ((Sample.size E (z n))⁻¹ * ·) (hs h)) (hG.support h)
  rw [dist_eq_norm, neg_smul, sub_neg_eq_add, ← borel_smul hg.bounded,
    ← borel_add hY hG.bounded, ← he, borel_norm hD₁ hD₂ (by omega)]
  exact Shell.mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
    (by omega) hD (hcost _ hr₂) hD₁ hD₂ hq₁

theorem gradient_substitute {P : Fiber} {C : Frame P u}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : P.E →ₗᵢ[ℝ] H) {y : H}
    (h : Width.Reading C (fun n => terminal (z n).j) j
      (fun n => grad (exp (z n).j) (stepReading E z A n) i) t y) :
    Width.Reading C (fun n => terminal (z n).j) j
      (Width.normalized T (fun n => (z n).j) (Sample.size E ∘ z)) t (-(1 / 3 : ℝ) • y) := by
  obtain ⟨x, hx, h₁⟩ := h
  refine ⟨-(1 / 3 : ℝ) • x, by rw [map_smul, hx], ?_⟩
  intro q hq
  have h₂ := lift_scale (h₁ _ hq) (tendsto_const_nhds (x := -(1 / 3 : ℝ)))
  have h₃ := (gradient_compare hν h₀ hz hd hv hc hp hV hu ht hq).add h₂
  rw [zero_add] at h₃
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
