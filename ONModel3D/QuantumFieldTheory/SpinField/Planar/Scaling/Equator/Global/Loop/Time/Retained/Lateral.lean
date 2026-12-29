module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrate the two paths of radial variation with the same
time kernel, then recover the positive edge cost. The horizontal
derivative is taken on its original finite label interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Probe.Straight.Edge
open Probe.Straight.Leakage (edge labels)
open UniqueCFT.Entropy.Sweep.Inner.Polygon (edgeCost_nonneg)
open UniqueCFT.Geometry.Polygon (open_rounded)

variable {n : ℕ} {w L H D J : ℝ} {V : ℝ → ℝ}

private theorem ascent (ha : 0 < α) (hh : 0 < H)
    (hm : Measurable V) (hv : ∀ s, 0 ≤ V s) (hj : Estimate α t V J) :
    (∀ᵐ v : ℝ, IntegrableOn (fun z => V (t+v+z)) (Ioo 0 H)) ∧
    Estimate α t (fun x => ∫ z in Ioo 0 H, V (x+z)) (exp (α*H) * (H*J)) := by
  refine path (U := fun _ => V) (P := fun _ => J) ha (hm.comp measurable_snd)
    (fun _ => hv) (fun _ _ => hj) (integrableOn_const measure_Ioo_lt_top.ne) ?_
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hh.le,smul_eq_mul]

theorem lateral (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (h : Budget (entropy ν) α p t A)
    (hD : ∀ s, Tube.reading (entropy ν) s ∈ Icc 0 D)
    (hn : 2 ≤ n) (hnw : 1000 ≤ (n:ℝ)*w)
    (hL : log ((n:ℝ)*w*(1/12)) = L) (hH : log ((n:ℝ)*w*(1/16)) = H)
    (hl : 0 < L) (hh : 0 < H) (hm : Measurable V) (hv : ∀ s, 0 ≤ V s)
    (hu : ∀ q s : ℝ, exp s < q → flow (entropy ν) n q s ≤ V s)
    (hj : Estimate α t V J) :
    Estimate α t (fun s => ∫ x in labels, edge (entropy ν) n w s x)
      ((exp (α*L) * (32*A*((n:ℝ)^(1/4:ℝ)*(1+L))) +
        exp (α*H) * (H*J) + D) / ((n:ℝ)*w)) := by
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hn' : 0 < n := by omega
  have hw := (by norm_num : (0:ℝ) < 1000).trans_le hnw
  have hw' := pos_of_mul_pos_right hw (Nat.cast_nonneg _)
  obtain ⟨hi,hl'⟩ := descent hν ha hp hn hl h
  obtain ⟨hi',hh'⟩ := ascent ha hh hm hv hj
  have he := ((hl'.add hh').add (Estimate.constant ha t D)).mul (inv_pos.mpr hw).le
  rw [div_eq_inv_mul]
  refine he.mono_ae ha ?_ ?_ ?_
  · exact (Leakage.measurable_edge (entropy ν) hn' w).stronglyMeasurable.integral_prod_right.measurable
  · intro s
    exact integral_nonneg fun _ => edgeCost_nonneg hs (open_rounded _ _ _) _
      ((Leakage.cut_half hn).trans (half_le_self pi_pos.le))
  filter_upwards [hi,hi'] with v hv₁ hv₂
  rw [le_inv_mul_iff₀ hw]
  refine (endpoint hs hD hn hw' hnw
    (Leakage.integrable_edge_label hs hn' w (t+v))).trans (add_le_add_left ?_ D)
  refine compare_label hs hn hnw hL hH hl hh (lowerCost_nonneg hs hf hn L) hv ?_ hu hv₁ hv₂
  intro z hz
  exact negative_flow hs hf (hD _).1 hn (exp_lt_exp.mpr (by linarith only [hz.2]))
    (shortSide_valid hn L z).1 (shortSide_le hn hz.2 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
