module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Visit
import Mathlib.Tactic.Positivity

/-! The common primitive on a sampled visit meets all measurability
and geometric requirements for the compact passage. Both shrinking
holes use the very same sample and the smoothing width is the
square of the smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open Equator.Quiet.Profile.Primitive (Family Control)

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ}

def frame (ν : Grid.Law) (V : ℝ → Fin 3 → Observable) (A : ℝ → ℝ → ℝ → Observable)
    (z : ℕ → Sample) (w : ℕ → Window) (i : ℕ) : Frame :=
  ⟨ν, (z i).j, (w i).v ^ 2, atVisit A z i, V (z i).j⟩

def limits (E : Correction Y F O m b t₀) (z : ℕ → Sample) (a c d f B : ℝ) (i : ℕ) : Window :=
  Window.shrink a c d f B (atStep E (z i))

theorem visit (hν : IsFreeBoundaryState betaChi ν)
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    {a c d f B : ℝ} (ha : 0 < a) (hd : 0 < d) (hB : 0 < B) :
    let w := limits E z a c d f B
    Prepared u (frame ν V A z w) w := by
  have hm := (tendsto_atStep hz ht).mono_left hu
  refine ⟨(tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu, ?_,
    tendsto_exp_atTop.comp (hm.const_mul_atTop hd), .of_forall fun _ => hν,
    .of_forall fun _ => pow_pos (exp_pos _) _, ?_, .of_forall fun _ => exp_pos _⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ => mul_pos hB (exp_pos _)⟩
    have hh := (tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop ha)).const_mul B
    rw [mul_zero] at hh
    exact hh.congr fun i => by simp only [limits, Window.shrink, neg_mul, Function.comp_apply]
  filter_upwards [(visit_primitive h hO hz ht hv).filter_mono hu, hm.eventually_ge_atTop 0]
    with i hi hp
  exact (hi.at_one g.rate.le hp).1.bounded


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
