module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A uniform choice of physical radius makes every centered row estimate
smaller than a prescribed tolerance. The extra lattice spacing covers
the interactions incident to the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Thermal.Dose.Transport.Physical.Pinch (Bright)
open Equator.Rigid.Special.Axis.Purity.Insert (wall_large scale_large wall_below)
open Equator.Plane (layer)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ}

private theorem ratio (ht : Tendsto t U atTop) {r : ℝ} (hr : 0 < r) (hs : r < 1/1280) :
    ∀ᶠ i in U,
      let m := ⌊r * Real.exp (t i)⌋₊ + 1
      let n := ⌊1/32 * Real.exp (t i)⌋₊
      10 * m ≤ n ∧ (m:ℝ)/n ≤ 128*r := by
  filter_upwards [wall_large ht hr 1,scale_large ht 64] with i hi hE
  let E := Real.exp (t i)
  let m := ⌊r * E⌋₊ + 1
  let n := ⌊1/32 * E⌋₊
  have h₁ : (⌊r * E⌋₊ : ℝ) ≤ r * E := Nat.floor_le (mul_nonneg hr.le (Real.exp_pos _).le)
  have h₂ : (1 : ℝ) ≤ (⌊r * E⌋₊ : ℝ) := by exact_mod_cast hi
  have hm : (m:ℝ) ≤ 2 * (r * E) := by
    simp only [m,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]
  have hn : E ≤ 64 * (n:ℝ) := by
    change 64 ≤ E at hE
    dsimp only [n]
    linarith only [Nat.lt_floor_add_one (1/32 * E),hE]
  have he : 0 < E := Real.exp_pos _
  have hn' : 0 < (n:ℝ) := by linarith only [hn,he]
  have hmn : (m:ℝ) ≤ 128*r*n := by
    refine hm.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hn hr.le]
  constructor
  · have h : (10:ℝ) * m ≤ n := by nlinarith only [hmn,mul_lt_mul_of_pos_right hs hn']
    exact_mod_cast h
  exact (div_le_iff₀ hn').mpr hmn

theorem radius (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : Patch) (X : Ultra.operators Wave.Layer),
      InRect (nested U W) t (Metric.ball 0 r) P → Bright (nested U W) P X →
      (∀ p, ‖X.val p‖ ≤ 1) → ∀ᶠ i in U, ∀ x : Whole ν,
        ‖error (Edge.rowWeak ν W i X) ((step hν ^ count t 1 i) x)‖ ≤ ε * ‖x‖ ^ 2 := by
  obtain ⟨C,hC,hc⟩ := row hν hW
  have hl : Tendsto (fun u : ℝ => C * Real.sqrt (128*u)) (𝓝[>] 0) (𝓝 0) := by
    have ht₀ : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((ht₀.const_mul (128 : ℝ)).sqrt.const_mul C)
  have hsel : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1/1280 ∧ C * Real.sqrt (128*r) < ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/1280 by norm_num),
      hl.eventually (gt_mem_nhds hε)] with r hr hsmall
    exact ⟨hr.1,hr.2,hsmall⟩
  obtain ⟨r,hr,hs,hsmall⟩ := hsel.exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  refine ⟨r,hr,fun P X hP hX hK => ?_⟩
  filter_upwards [window hW hr hP hX,wall_large ht hr N,ratio ht hr hs,
    wall_below ht (show (0:ℝ) ≤ 1/32 by norm_num) (show 16*((1:ℝ)/32) < 1 by norm_num)]
    with i hi hNi hratio hwall x
  have h := hN _ (Nat.le.step hNi) _ _ hratio.1 hwall X i _ hi hK (window_box _) x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio.2) hC.le).trans hsmall.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
