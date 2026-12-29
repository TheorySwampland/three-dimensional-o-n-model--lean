module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Word

/-! Every atom has all finite moments. The homogeneous measure
assigns a common norm to all its translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open StatisticalMechanics MeasureTheory Reference Reading Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

theorem atom_moment (r : ℕ) (u : Site) (f : Hilbert q) (p : ℕ) :
    MemLp (atom hk r u f) p q.toMeasure := by
  let S := move u (box r)
  let a := table hk r u f
  refine MemLp.of_bound (Lp.memLp _).aestronglyMeasurable (∑ x, ‖a x‖) ?_
  filter_upwards [Terminal.evaluate_word q S a] with x hx
  rw [show (atom hk r u f) x = a (S.restrict x) from hx]
  exact Finset.single_le_sum (f := fun y => ‖a y‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem shift_preserves (hh : Homogeneous q) (u : Site) :
    MeasurePreserving (Reference.shift u) q.toMeasure q.toMeasure :=
  ⟨measurable_shift _,congrArg ProbabilityMeasure.toMeasure (hh u)⟩

theorem atom_comp (hh : Homogeneous q) (r : ℕ) (u : Site) (f : Hilbert q) :
    ⇑(atom hk r u f) =ᵐ[q.toMeasure] ⇑((source hk).slice cubes r f) ∘ Reference.shift u := by
  have he := (shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp
    (atom_ae hk r 0 f)
  rw [atom_origin] at he
  have hz (x : Site → A) : Reference.shift 0 x = x := by
    funext i
    exact congrArg x (zero_add i)
  simp_rw [hz] at he
  exact (atom_ae hk r u f).trans he.symm

theorem atom_norm (hh : Homogeneous q) (r : ℕ) (u : Site) (f : Hilbert q) (p : ℕ) :
    lpNorm (atom hk r u f) p q.toMeasure =
      lpNorm ((source hk).slice cubes r f) p q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae (atom_comp hk hh r u f)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (Lp.memLp ((source hk).slice cubes r f)).aestronglyMeasurable (shift_preserves hh u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
