module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Ward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reach the signed derivative bounds on every sequence of valid
visits. No compactness or convergence hypothesis on a mixed table
is used to control the coefficient in amplitude units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

theorem trace_bound (hν : IsFreeBoundaryState betaChi ν)
    (hf : Family g ν Y O' V b t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (w : ℕ → Rigid.Special.Source.Lattice.Window) (hd : d ∈ Ioc (0:ℝ) g.c) :
    TraceBound u (sampled ν V X z w) (outer E z d) (Sample.size E ∘ z) := by
  have h₁ := tendsto_atStep hz ht
  have h₂ : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have h₃ := tendsto_exp_atTop.comp h₂
  have h₄ := tendsto_exp_atTop.comp (h₁.const_mul_atTop hd.1)
  have h₅ := tendsto_exp_neg_atTop_nhds_zero.comp (h₁.const_mul_atTop g.rate)
  intro B
  filter_upwards [Ioo_mem_nhdsGT (traceRadius_pos (-B))] with h hh
  obtain ⟨R,T,H,hH,ha⟩ := traceSum_finite hν B hh.1 hh.2.le g.cost_pos.le
  refine ⟨H,hH,Filter.Eventually.filter_mono hu ?_⟩
  have hh' : h/64 ≤ 1 := by linarith only [hh.2,traceRadius_le (-B),hh.1]
  filter_upwards [visit_primitive hf hO hz ht hv,h₁.eventually_ge_atTop 0,
    h₂.eventually_ge_atTop T,(h₃.const_mul_atTop hh.1).eventually_ge_atTop 128,
    h₄.eventually_ge_atTop R,h₅.eventually_le_const (div_pos hh.1 (by norm_num) : 0 < h/64),
    hv.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi hm hj hr hl he hu' s hs
  exact ha (F := sampled ν V X z w i) rfl hj hs hl
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd.2 hm)) hr
    ⟨he,hh'.trans (one_le_exp (mul_nonneg g.rate.le hm))⟩
    ⟨(hz i).1.1.le,hu'⟩ (hz i).size_pos hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
