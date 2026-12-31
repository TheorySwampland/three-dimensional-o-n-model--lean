module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smoothing scale, its lattice radius, and the two
physical holes on the sampled visit. Keep the measured
amplitude and the observable from that same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile.Insertion (Frame)
open Critical NonGaussian Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Primitive (Control Family)
open Source.Lattice (frame limits Window)
open scoped Topology

variable {ν : Stress.Fixed.Construction.Mesh.Grid.Law}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {f : ℝ → ℝ} {t₀ τ b d q L D : ℝ} {E : Correction Y F O m f t₀}
    {z : ℕ → Sample} {u : Ultrafilter ℕ} {X : ℝ → ℝ → ℝ → Observable}
    {V : ℝ → Fin 3 → Observable} {g : Control}

theorem holes (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hu : (u : Filter ℕ) ≤ atTop) (hb : 0 < b) (hd : b ≤ d) (q L D : ℝ) :
    let w := limits E z b d q L D
    Tendsto (fun i => (w i).u) u (𝓝 0) ∧
    Tendsto (fun i => (w i).v) u (𝓝 0) ∧
    ∀ᶠ i in u, (w i).v ≤ (w i).u := by
  have hm := (tendsto_atStep hz ht).mono_left hu
  refine ⟨?_,?_,?_⟩
  · simpa only [limits,Window.shrink,Function.comp_apply,neg_mul] using!
      tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop hb)
  · simpa only [limits,Window.shrink,Function.comp_apply,neg_mul] using!
      tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop (hb.trans_le hd))
  filter_upwards [hm.eventually_ge_atTop 0] with i hi
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hi)

theorem smooth_radius (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hu : (u : Filter ℕ) ≤ atTop) (hd' : 16*d ≤ 1)
    (ν : Stress.Fixed.Construction.Mesh.Grid.Law) (V : ℝ → Fin 3 → Observable)
    (X : ℝ → ℝ → ℝ → Observable) (b q L D : ℝ) :
    Fine u (frame ν V X z (limits E z b d q L D)) := by
  have hj : Tendsto (fun i => ((z i).j:ℝ)) u atTop :=
    (tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu
  refine tendsto_atTop_mono' _ ?_
    (tendsto_exp_atTop.comp (hj.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [(ht.mono_left hu).eventually_ge_atTop 0,
    ((tendsto_atStep hz ht).mono_left hu).eventually_ge_atTop 0] with i hi hi'
  have h₀ : 0 ≤ (z i).L := hi.trans (min_le_left ..)
  have h₁ : atStep E (z i) ≤ (z i).j :=
    (min_le_right ..).trans ((min_le_left ..).trans (sub_le_self _ h₀))
  change exp (1/2*(z i).j) ≤ exp (-d * atStep E (z i))^2 * exp (z i).j
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [h₁,hi',mul_le_mul_of_nonneg_right hd' hi']

theorem setup (hν : IsFreeBoundaryState betaChi ν)
    (h : Family g ν Y O' V f t₀ E.β τ X) (ho : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (hd : 0 < d) (b q L D : ℝ) :
    let R := frame ν V X z (limits E z b d q L D)
    Setup u R ν (Reference.reading R (Sample.size E ∘ z)) := by
  have hh := (holes hz ht hu hd le_rfl q L D).2.1
  refine ⟨hu,hν,fun _ => rfl,(tendsto_atTop_mono (fun i => (hz i).depth_le) ht).mono_left hu,
    .of_forall fun i => pow_pos (exp_pos _) _, ?_, (Mixed.sampled_scalar h ho hz ht hv hu).price⟩
  simpa only [zero_pow (by decide : 2 ≠ 0)] using! hh.pow 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
