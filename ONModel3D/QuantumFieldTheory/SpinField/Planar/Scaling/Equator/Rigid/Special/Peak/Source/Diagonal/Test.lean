module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.MovingCost
import Mathlib.Tactic.Positivity

/-! Two terms in a translated diagonal integral. The translation may
depend on all motion parameters. Neither the insertion positions nor
the subtracted density are differentiated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Insertion (regularPart plateau plateau_smooth)
open Equator.Quiet.Sphere renaming weight → density

variable {X ι : Type*} {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n : ℝ}
    {a : X → Point 2} {u : X → ℝ}

def poleAt (u : X → ℝ) (a : X → Point 2) (p : X × Point 2) :=
  u p.1 • (p.2 + a p.1)

def partAt (K : Kernel) (ε n ρ : ℝ) (u : X → ℝ) (a : X → Point 2)
    (v : (X × Point 2) × Point 2) :=
  regularPart ε (speedShift n ρ (a v.1.1) v.2 (u v.1.1)) v.2 (K v.2) v.1.2

def massAt (m : Point 2 → ℝ) (n ρ : ℝ) (u : X → ℝ) (a : X → Point 2)
    (v : X × Point 2) :=
  speedShift n ρ (a v.1) v.2 (u v.1) v.2 * m v.2

def fee (C ε : ℝ) (p : X × Point 2) := density 3 p.2 * C * Insertion.loss ε

def amount [MeasurableSpace X] (μ : Measure X) (K : Kernel) (m : Point 2 → ℝ)
    (ε n ρ : ℝ) (u : X → ℝ) (a : X → Point 2) :=
  (∫ v, massAt m n ρ u a v ∂μ.prod volume) +
    ∫ v, partAt K ε n ρ u a v ∂(μ.prod volume).prod volume

theorem speed_measurable (n : ℝ) : Measurable (speedAt n) := by
  have hw : Measurable (fun v : Parameters => Cap.window n v.1.1) :=
    (Cap.window_smooth n).continuous.measurable.comp (measurable_fst.comp measurable_fst)
  unfold speedAt speedTest
  apply hw.mul
  simp only [Motion.velocity, localTerm, mixedTerm, Motion.rate, Motion.denominator, quadratic_dot, dotProduct]
  fun_prop

theorem speed_limit {l : Filter ι} {ρ : ι → ℝ} {r : ι → Point 2}
    (n : ℝ) {q z : Point 2} {u : ℝ} (hρ : Tendsto ρ l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    (h : 0 < denominator q z u) :
    Tendsto (fun i => speedShift n (ρ i) (r i) z u q) l (𝓝 (speedShift n 0 0 z u q)) := by
  have hh := (tendsto_const_nhds.add hr : Tendsto (fun i => q + r i) l (𝓝 (q + 0)))
  have ht := (hh.prodMk_nhds (tendsto_const_nhds (x := z))).prodMk_nhds
    ((tendsto_const_nhds (x := u)).prodMk_nhds hρ)
  change Tendsto (speedAt n ∘ (fun i => ((q + r i, z), u, ρ i))) l
    (𝓝 (speedAt n ((q + 0, z), u, 0)))
  refine (speed_smooth n (v := ((q + 0, z), u, 0)) (localTerm_pos le_rfl _ _) ?_).continuousAt.tendsto.comp ht
  simpa only [mixedTerm, add_zero, zero_mul] using h

variable [MeasurableSpace X]

theorem pole_measurable (hu : Measurable u) (ha : Measurable a) : Measurable (poleAt u a) :=
  (hu.comp measurable_fst).smul (measurable_snd.add (ha.comp measurable_fst))

theorem part_measurable (hK : Measurable (Function.uncurry K))
    (hu : Measurable u) (ha : Measurable a) (ε n ρ : ℝ) :
    Measurable (partAt K ε n ρ u a) := by
  let Y := (X × Point 2) × Point 2
  have h₁ : Measurable (fun v : Y => v.1.1) := measurable_fst.comp measurable_fst
  have h₂ : Measurable (fun v : Y => v.1.2) := measurable_snd.comp measurable_fst
  have ht : Measurable (fun v : Y => (u v.1.1, ρ)) := (hu.comp h₁).prodMk measurable_const
  have hm (y : Y → Point 2) (hy : Measurable y) :=
    (speed_measurable n).comp (((hy.add (ha.comp h₁)).prodMk measurable_snd).prodMk ht)
  exact ((hm _ h₂).sub ((hm _ measurable_snd).mul
    ((plateau_smooth ε).continuous.measurable.comp h₂))).mul
      (hK.comp (measurable_snd.prodMk h₂))

theorem mass_measurable (hm : Measurable m) (hu : Measurable u) (ha : Measurable a) (n ρ : ℝ) :
    Measurable (massAt m n ρ u a) := by
  have ht : Measurable (fun p : X × Point 2 => (u p.1, ρ)) :=
    (hu.comp measurable_fst).prodMk measurable_const
  exact ((speed_measurable n).comp
    (((measurable_snd.add (ha.comp measurable_fst)).prodMk measurable_snd).prodMk ht)).mul
      (hm.comp measurable_snd)

theorem fee_integrable (μ : Measure X) [IsFiniteMeasure μ] (C ε : ℝ) :
    Integrable (fee C ε) (μ.prod volume) :=
  ((density_integrable.comp_snd μ).mul_const C).mul_const _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
