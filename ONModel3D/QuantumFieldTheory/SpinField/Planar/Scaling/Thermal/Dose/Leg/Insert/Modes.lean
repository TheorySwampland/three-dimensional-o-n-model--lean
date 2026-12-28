module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Transverse

/-! The even and odd projections for an arbitrary preparation
radius. Their limiting Gram forms have one common coefficient
per endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)

variable {E : Type} {p : ℝ}

def buffer (k : ℕ) := 4 * step k

theorem buffer_limit : Tendsto buffer atTop (𝓝[>] 0) := by
  have ht : Tendsto step atTop (𝓝 0) := step_limit.mono_right nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => ?_⟩
  · unfold buffer
    simpa only [mul_zero] using ht.const_mul 4
  exact mul_pos (by norm_num : (0:ℝ) < 4) (step_unit k).1

theorem buffer_small : ∀ᶠ k : ℕ in atTop, 0 < buffer k ∧ buffer k < 1/4 :=
  buffer_limit.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num)))

def form (p : ℝ) (Y : Option E → Magnetic K Δ) (k : ℕ) (v w : Option E) :=
  ⟪Y v,normalized (magneticExtension K) Δ p (buffer k) (Y w)⟫_ℝ

theorem rank (h : Geometry K Δ) (hx : Eigen (magneticExtension K) Δ p x) (hp : 0 ≤ p)
    (Y : Option E → Magnetic K Δ) (hy : ∀ v, Y v ∈ sector p x) :
    ∃ a : Option E → ℝ, ∀ v w,
      Tendsto (fun k => form p Y k v w) atTop (𝓝 (a v * a w)) := by
  refine ⟨fun v => ⟪Y v,x⟫_ℝ,fun v w => ?_⟩
  have ht := (Leg.limit h.conformal h.bounded hx hp (hy w)).comp buffer_limit
  have hs := (tendsto_const_nhds (x := Y v)).inner (𝕜 := ℝ) ht
  rw [real_inner_smul_right,mul_comm] at hs
  exact hs

def evenForm (i : Fin 3) (Y : Option E → Magnetic K Δ) :=
  form Δ (fun v => Leg.mean i (Y v))

def oddForm (i : Fin 3) (Y : Option E → Magnetic K Δ) :=
  form (Δ+1) (fun v => deviation i (Y v))

theorem modes (h : Geometry K Δ) (h₀ : 0 < Δ) (hΔ : Δ < 1)
    (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (Y : Option E → Magnetic K Δ) (hy : ∀ v, Y v ∈ realSpan K Δ)
    (hz : ∀ v, Balanced (pair i).2 (Y v)) :
    ∃ a b : Option E → ℝ, ∀ v w,
      Tendsto (fun k => evenForm i Y k v w) atTop (𝓝 (a v * a w)) ∧
      Tendsto (fun k => oddForm i Y k v w) atTop (𝓝 (b v * b w)) := by
  obtain ⟨a,ha⟩ := rank h (h.eigen 0) h₀.le (fun v => Leg.mean i (Y v))
    (fun v => hs (h.mean_mem (hy v) i))
  have hd := h.descendant hf h₀ hΔ hs
  obtain ⟨v,_,he,_,hv⟩ := hd (pair i).1
  obtain ⟨w,hw,he',_,hw'⟩ := hd (pair i).2
  obtain ⟨b,hb⟩ := rank h he (by positivity) (fun u => deviation i (Y u))
    (fun u => h.filtered h₀ (pair_ne i).1 (pair_ne i).2 (pair_lt i).ne
      (hy u) (hz u) he hv hw he' hw')
  exact ⟨a,b,fun u z => ⟨ha u z,hb u z⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
