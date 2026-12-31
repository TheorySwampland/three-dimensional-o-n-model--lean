module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limit for any growing outer radius is determined by a
single calibration function of the logarithmic ratio. Derivatives
are read on the same physical frame. -/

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

def profile {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X) (r : ℝ) :=
  value A (exp (-r)) 0

theorem observed (hν : IsFreeBoundaryState betaChi ν)
    (hf : Family g ν Y O' V b t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (A : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (w : ℕ → Window) (hd : d ∈ Ioc (0:ℝ) g.c)
    {p : ℝ} (hc : ∀ s, Calibrates A p s) :
    Observed u (frame ν V X z w) (outer E z d) (Sample.size E ∘ z) (profile A) := by
  intro s
  have ht' := tendsto_exp_neg_atTop_nhds_zero.const_mul 4
  rw [mul_zero] at ht'
  have he := ht'.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  filter_upwards [ht'.eventually_lt_const (exp_pos (s-1)),
    he.eventually_lt_const (exp_pos (0-1))] with r hr hr'
  have hu₁ := visit hν hf hO hz ht hv hu A w hd (exp_pos _) hr
  have hu₂ := visit hν hf hO hz ht hv hu A w hd (exp_pos _) hr'
  have hm : Tendsto (fun R => exp s * R) atTop atTop :=
    tendsto_id.const_mul_atTop (exp_pos s)
  have heq : exp s * exp (-(r+s)) = exp (-r) := by
    rw [← exp_add, show s + -(r+s) = -r by ring]
  have hl : value A (exp (-r)) s = value A (exp (-(r+s))) 0 := by
    refine tendsto_nhds_unique (hu₁.2.comp hm) (hu₂.2.congr fun R => ?_)
    have hk := average_scale A (hc s) (exp_pos (-(r+s))) hr' R
    rw [heq] at hk
    exact hk.symm
  rw [profile, ← hl]
  exact hu₁.1

theorem physical_bound (hν : IsFreeBoundaryState betaChi ν)
    (hf : Family g ν Y O' V b t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (A : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (w : ℕ → Window) (hd : d ∈ Ioc (0:ℝ) g.c) :
    TraceBound u (frame ν V X z w) (outer E z d) (Sample.size E ∘ z) := by
  have hm := (tendsto_atStep hz ht).mono_left hu
  have hm' := tendsto_exp_atTop.comp (hm.const_mul_atTop hd.1)
  have ht' : Tendsto (Cloud.time (frame ν V X z w)) u atTop :=
    (tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu
  refine traceBound (F := frame ν V X z w) (a := Sample.size E ∘ z)
    (M := fun i => atStep E (z i)) (c := g.c) (r := Sample.ν ∘ z)
    (L := outer E z d) A (fun _ => rfl) ht' hν hu g.cost_pos.le hm' ?_
  filter_upwards [(visit_primitive hf hO hz ht hv).filter_mono hu, hm.eventually_ge_atTop 0,
    (hv.mono_left hu).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi hm hr
  exact ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd.2 hm), (hz i).size_pos,
    ⟨(hz i).1.1.le, hr⟩, hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
