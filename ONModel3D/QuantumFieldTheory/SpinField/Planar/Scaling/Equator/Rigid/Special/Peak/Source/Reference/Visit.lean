module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Visit
import Mathlib.Tactic.Positivity

/-! The sampled primitive and the original integration grid
supply the contact calibration. Any positive exponential rate
below the primitive width is allowed for the last cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Peak Peak.Curvature Peak.Wall
open Equator.Quiet.Profile.Primitive (Control Family)
open Mesh.Grid (Law)
open Source.Lattice (frame Window)
open Mixed (Table)

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Law} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

def outer (E : Correction Y F O m b t₀) (z : ℕ → Sample) (d : ℝ) (i : ℕ) :=
  exp (d * atStep E (z i))

theorem visit (hν : IsFreeBoundaryState betaChi ν)
    (hf : Family g ν Y O' V b t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (A : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (w : ℕ → Window) (hd : d ∈ Ioc (0:ℝ) g.c) (hh : 0 < h) (hr : 4*h < exp (s-1)) :
    Tendsto (fun i => (frame ν V X z w i).traceAverage (outer E z d i) h s /
      Sample.size E (z i)) u (𝓝 (value A h s)) ∧
      Tendsto (fun R => average A R h s) atTop (𝓝 (value A h s)) := by
  have hm := (tendsto_atStep hz ht).mono_left hu
  have hm' := tendsto_exp_atTop.comp (hm.const_mul_atTop hd.1)
  have ht' : Tendsto (Cloud.time (frame ν V X z w)) u atTop :=
    (tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu
  refine limit (F := frame ν V X z w) (a := Sample.size E ∘ z)
    (M := fun i => atStep E (z i)) (c := g.c) (r := Sample.ν ∘ z)
    (L := outer E z d) A (fun _ => rfl) ht' hν hu hh hr g.cost_pos.le hm' ?_
  filter_upwards [(visit_primitive hf hO hz ht hv).filter_mono hu, hm.eventually_ge_atTop 0,
    (hv.mono_left hu).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi hm hr
  exact ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd.2 hm), (hz i).size_pos,
    ⟨(hz i).1.1.le, hr⟩, hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
