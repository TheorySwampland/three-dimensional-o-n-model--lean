module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Lateral

/-! Use weighted secants at one fixed temperature to cover the horizontal observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Equator.Loop.Probe.Straight.Edge
variable {n : ℕ} {L : ℝ}

private noncomputable def bill (A : ℝ) (n : ℕ) (L z : ℝ) :=
  8*(Edge.kernel n L z*A) + 8*(n:ℝ)^(1/4:ℝ)*A

private theorem bill_bound (hn : 2 ≤ n) (hl : 0 < L) (ha : 0 ≤ A) :
    IntegrableOn (bill A n L) (Ioo 0 L) ∧
    (∫ z in Ioo 0 L, bill A n L z) ≤ 32*A*((n:ℝ)^(1/4:ℝ)*(1+L)) := by
  obtain ⟨hi,h⟩ := kernel_integral hl hn
  have hc : IntegrableOn (fun _ => 8*(n:ℝ)^(1/4:ℝ)*A) (Ioo 0 L) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine ⟨((hi.mul_const A).const_mul 8).add hc,?_⟩
  unfold bill
  rw [integral_add ((hi.mul_const A).const_mul 8) hc,integral_const_mul,integral_mul_const,
    setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hl.le,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right h ha,
    mul_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ)) ha]

theorem descent (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hn : 2 ≤ n) (hl : 0 < L)
    (h : Budget (Surface.entropy τ) α p t A) :
    (∀ᵐ v : ℝ, IntegrableOn (fun z => lowerCost (Surface.entropy τ) n L z (t+v+z)) (Ioo 0 L)) ∧
    Estimate α t (fun x => ∫ z in Ioo 0 L, lowerCost (Surface.entropy τ) n L z (x+z))
      (exp (α*L) * (32*A*((n:ℝ)^(1/4:ℝ)*(1+L)))) := by
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have hA := zero_le_one.trans h.one
  have hu : Estimate α t (moment (Surface.entropy τ)) A := by
    obtain ⟨hi,hm⟩ := Signal.moment hs hf ha (Drift.Prefix.straight hI τ ha t) hp
    exact ⟨hi,hm.trans h.signal⟩
  obtain ⟨hi,hb⟩ := bill_bound hn hl hA
  refine path ha (lowerCost_measurable hs hf hn L)
    (lowerCost_nonneg hs hf hn L) ?_ hi hb
  intro z hz
  have hv := shortSide_valid hn L z
  have hr : Estimate α t (arm (Surface.entropy τ) (shortSide n L z)) (Edge.kernel n L z * A) :=
    ⟨Drift.Prefix.secant hI τ ha hv.1 t,(h.arm _ hv).trans
      (mul_le_mul_of_nonneg_right (kernel_le hn hz.2) hA)⟩
  exact (hr.mul (by norm_num : (0:ℝ) ≤ 8)).add
    (hu.mul (by positivity : 0 ≤ 8*(n:ℝ)^(1/4:ℝ)))

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Equator.Loop.Probe.Straight.Edge
open Equator.Loop.Probe.Straight.Leakage (edge labels)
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

theorem lateral (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (h : Budget (Surface.entropy τ) α p t A)
    (hD : ∀ s, Tube.reading (Surface.entropy τ) s ∈ Icc 0 D)
    (hn : 2 ≤ n) (hnw : 1000 ≤ (n:ℝ)*w)
    (hL : log ((n:ℝ)*w*(1/12)) = L) (hH : log ((n:ℝ)*w*(1/16)) = H)
    (hl : 0 < L) (hh : 0 < H) (hm : Measurable V) (hv : ∀ s, 0 ≤ V s)
    (hu : ∀ q s : ℝ, exp s < q → Edge.flow (Surface.entropy τ) n q s ≤ V s)
    (hj : Estimate α t V J) :
    Estimate α t (fun s => ∫ x in labels, edge (Surface.entropy τ) n w s x)
      ((exp (α*L) * (32*A*((n:ℝ)^(1/4:ℝ)*(1+L))) +
        exp (α*H) * (H*J) + D) / ((n:ℝ)*w)) := by
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have hn' : 0 < n := by omega
  have hw := (by norm_num : (0:ℝ) < 1000).trans_le hnw
  have hw' := pos_of_mul_pos_right hw (Nat.cast_nonneg _)
  obtain ⟨hi,hl'⟩ := descent hI τ ha hp hn hl h
  obtain ⟨hi',hh'⟩ := ascent ha hh hm hv hj
  have he := ((hl'.add hh').add (Estimate.constant ha t D)).mul (inv_pos.mpr hw).le
  rw [div_eq_inv_mul]
  refine he.mono_ae ha ?_ ?_ ?_
  · exact (Leakage.measurable_edge (Surface.entropy τ) hn' w).stronglyMeasurable.integral_prod_right.measurable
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained
end
