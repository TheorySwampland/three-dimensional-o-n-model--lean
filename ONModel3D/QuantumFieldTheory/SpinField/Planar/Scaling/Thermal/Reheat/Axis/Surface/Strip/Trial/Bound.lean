module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Dense
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dense thermal vacuum tests transfer periodic bounds to the physical row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open Surface.Plane.Edge (digit)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open Matrix

abbrev K (β : Length.Band) (P : Period) (v : ℕ × ℕ) : P.Op v :=
  Strip.Flat.layer β v.2 (P.b v.1) (P.d v.1)

/-- Bounds on finite transfer matrices pass to the infinite-volume operator
when the endpoint trials converge on a dense family of local vacuum vectors. -/
theorem bound_of_trials (P : Period) (β : Length.Band)
    (D : ℕ) (M : ∀ v, P.Op v)
    (T : Surface.Plane.Whole β →L[ℂ] Surface.Plane.Whole β) {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ᶠ v in limits, ‖M v‖ ≤ ‖K β P v‖ ^ D * δ)
    (ht : ∀ q : ℕ → ℕ+, Tendsto (fun i => (q i).val) atTop atTop →
      ∀ (s t : Finset Bit) (A : Matrix (Row s) (Row s) ℂ) (B : Matrix (Row t) (Row t) ℂ),
        Tendsto (fun v : ℕ×ℕ => Strip.Flat.trial β (q v.1) D (P.present v A) (M v) (P.present v B))
          limits (𝓝 ⟪Surface.Plane.Edge.digit β s A (unitVector β), T (Surface.Plane.Edge.digit β t B (unitVector β))⟫))
    (hg : ∀ q : ℕ → ℕ+, Tendsto (fun i => (q i).val) atTop atTop →
      ∀ (s : Finset Bit) (A : Matrix (Row s) (Row s) ℂ),
        Tendsto (fun v : ℕ×ℕ => Strip.Flat.close β (q v.1) ((P.present v A)ᴴ * P.present v A))
          limits (𝓝 ((‖Surface.Plane.Edge.digit β s A (unitVector β)‖ : ℂ)^2)))
    (hd : Dense {x | ∃ (s : Finset Bit) (A : Matrix (Row s) (Row s) ℂ), x = Surface.Plane.Edge.digit β s A (unitVector β)}) :
    ‖T‖ ≤ δ := by
  let k (i : ℕ) : ℕ+ := ⟨i+1, Nat.succ_pos i⟩
  choose q hq using fun i : ℕ => Strip.Flat.trace_tail β (P.b i) (P.d i) D (k i)
  have hqInf : Tendsto (fun i => (q i).val) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans ((hq i).1 : (k i).val ≤ (q i).val)) tendsto_id
  let e (v : ℕ×ℕ) : ℝ := 1 / ((v.1 : ℝ)+1)
  have hZ : ∀ᶠ v : ℕ×ℕ in limits,
      ‖K β P v‖ ^ D * Strip.Flat.Z β v.2 (q v.1) (P.b v.1) (P.d v.1) ≤
        (1+e v) * Strip.Flat.Z β v.2 (Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D) (P.b v.1) (P.d v.1) := by
    refine eventually_curry_iff.mpr (.of_forall fun i => ?_)
    filter_upwards [(hq i).2.2] with n hn
    simpa [e, k, Equator.Loop.Time.Light.Slab.Flat.extend, Nat.cast_add] using hn
  have hfst : Tendsto Prod.fst limits (atTop : Filter ℕ) :=
    tendsto_fst.mono_left curry_le_prod
  have he : Tendsto e limits (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hfst
  have hc : Tendsto (fun v => ((1+e v)*δ)^2) limits (𝓝 (δ^2)) := by
    simpa only [add_zero, one_mul] using ((tendsto_const_nhds (x := 1)).add he).mul_const δ |>.pow 2
  let _ : NeBot limits := ⟨fun h => by
    have hf : ∀ᶠ _ : ℕ×ℕ in limits, False := by simp [h]
    obtain ⟨_, hi⟩ := (eventually_curry_iff.mp hf).exists
    exact hi.exists.elim fun _ hfalse => hfalse⟩
  let S : Set (Surface.Plane.Whole β) :=
    {x | ∃ (s : Finset Bit) (A : Matrix (Row s) (Row s) ℂ), x = Surface.Plane.Edge.digit β s A (unitVector β)}
  let C : Set (Surface.Plane.Whole β × Surface.Plane.Whole β) :=
    {z | ‖⟪z.1, T z.2⟫‖ ≤ δ * ‖z.1‖ * ‖z.2‖}
  have hSC : S ×ˢ S ⊆ C := by
    rintro ⟨x, y⟩ ⟨⟨s, A, rfl⟩, ⟨t, B, rfl⟩⟩
    have hga := (hg q hqInf s A).norm
    have hgb := (hg q hqInf t B).norm
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hga hgb
    have h := le_of_tendsto_of_tendsto ((ht q hqInf s t A B).norm.pow 2)
      (hc.mul (hga.mul hgb)) (by
        filter_upwards [hM, hZ] with v hv hz
        exact Strip.Flat.trial_bound β (q v.1) D (P.present v A) (M v) (P.present v B) hδ hv hz)
    change ‖⟪Surface.Plane.Edge.digit β s A (unitVector β), T (Surface.Plane.Edge.digit β t B (unitVector β))⟫‖ ≤
      δ * ‖Surface.Plane.Edge.digit β s A (unitVector β)‖ * ‖Surface.Plane.Edge.digit β t B (unitVector β)‖
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    convert h using 1
    ring
  have hC : IsClosed C :=
    isClosed_le (continuous_fst.inner (T.continuous.comp continuous_snd)).norm
      ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
  have hall : ∀ z : Surface.Plane.Whole β × Surface.Plane.Whole β, z ∈ C := by
    have hclosure := closure_minimal hSC hC
    rw [(Dense.prod (show Dense S from hd) (show Dense S from hd)).closure_eq] at hclosure
    exact fun _ => hclosure (Set.mem_univ _)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hδ
  intro x y hx hy
  calc
    _ ≤ ‖⟪T x, y⟫‖ := Complex.re_le_norm _
    _ = ‖⟪y, T x⟫‖ := norm_inner_symm (𝕜 := ℂ) (T x) y
    _ ≤ δ := by
      have h : ‖⟪y, T x⟫‖ ≤ δ * ‖y‖ * ‖x‖ := hall (y,x)
      simpa only [hx, hy, mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
