module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! The derivative at every fine site is determined by the
root derivative. The proof transports the actual exterior projection
using its finite punctured-cylinder approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open scoped RealInnerProductSpace

omit [Nonempty A] in
theorem translate_expand (u : Site) (S : Finset Site) (a : (↥S → A) → ℝ) :
    translate hh u ((Hilbert.tests q).expand S a) =
      (Hilbert.tests q).expand (move u S) (fun x => a (x ∘ moveIndex u S)) := by
  apply Lp.ext
  exact (translate_ae hh u _).trans (((shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp
    (Terminal.evaluate_word q S a)).trans (Terminal.evaluate_word q (move u S)
      (fun x => a (x ∘ moveIndex u S))).symm)

include hk in
theorem translate_fixed (u i : Site) (f : Hilbert q) :
    condition q (u+i) (translate hh u (condition q i f)) =
      translate hh u (condition q i f) := by
  let F := fun n => (source hk).localize (puncture i n) f
  have ht := ((translate hh u).continuous.tendsto _).comp (puncture_limit hk i f)
  refine tendsto_nhds_unique
    (((condition q (u+i)).continuous.tendsto _).comp ht) (ht.congr fun n => ?_)
  change translate hh u (F n) = condition q (u+i) (translate hh u (F n))
  unfold F
  rw [Sample.localize_apply,Sample.projection,translate_expand]
  refine (condition_expand ?_ _).symm
  rw [mem_move]
  exact notMem_erase _ _

include hk in
theorem translate_condition (u i : Site) (f : Hilbert q) :
    condition q (u+i) (translate hh u f) = translate hh u (condition q i f) := by
  refine Eq.trans ?_ (translate_fixed hk hh u i f)
  refine condition_eq fun S hi x => ?_
  have hs : i ∉ move (-u) S := by
    intro h
    apply hi
    rw [← mem_move (-u) (u+i),neg_add_cancel_left]
    exact h
  have he (g : Hilbert q) :
      ⟪(Hilbert.tests q).word S x,translate hh u g⟫ =
      ⟪(Hilbert.tests q).word (move (-u) S) (x ∘ (moveIndex (-u) S).symm),g⟫ := by
    refine (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) _).trans ?_
    exact (event_translate hh u S x g).trans
      (L2.inner_indicatorConstLp_one (measurable_event _ _) (measure_ne_top _ _) _).symm
  rw [he,he,condition_inner hs]

theorem gradient_translate (e : Estimates hk) (u i : Site) (h : regular hk) :
    gradient hh e (u+i) h = shiftMap hk hh u (gradient hh e i h) := by
  apply Subtype.ext
  have hz := (Equiv.addLeft u).hasSum_iff.mpr (gradient_sum hh e (u+i) h)
  refine HasSum.unique hz (((translate hh u).hasSum (gradient_sum hh e i h)).congr_fun ?_)
  intro v
  change translate hh (u+v) h.val - condition q (u+i) (translate hh (u+v) h.val) =
    translate hh u (translate hh v h.val - condition q i (translate hh v h.val))
  rw [translate_add,ContinuousLinearMap.comp_apply,map_sub,translate_condition hk hh]

theorem gradient_all (e : Estimates hk) {h : regular hk} (hz : gradient hh e 0 h = 0)
    (i : Site) : gradient hh e i h = 0 := by
  simpa only [add_zero,hz,map_zero] using gradient_translate hk hh e i 0 h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
