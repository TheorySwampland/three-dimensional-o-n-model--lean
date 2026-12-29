module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Word.Moment

/-! Translations act by precomposition on the actual report space.
The representative commutes with every finite layer table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open StatisticalMechanics MeasureTheory Reference Reading Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [MeasurableSpace A] {q : Letters A} (hh : Homogeneous q)

def translate (u : Site) : Hilbert q →L[ℝ] Hilbert q :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift u) (shift_preserves hh u)).toContinuousLinearMap

theorem translate_ae (u : Site) (f : Hilbert q) :
    ⇑(translate hh u f) =ᵐ[q.toMeasure] ⇑f ∘ Reference.shift u :=
  Lp.coeFn_compMeasurePreserving f (shift_preserves hh u)

theorem translate_zero : translate hh 0 = ContinuousLinearMap.id ℝ (Hilbert q) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  refine (translate_ae hh 0 f).trans (.of_forall fun x => ?_)
  exact congrArg f (funext fun i => congrArg x (zero_add i))

theorem translate_add (u v : Site) :
    translate hh (u+v) = (translate hh u).comp (translate hh v) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have he := (translate_ae hh u (translate hh v f)).trans
    ((shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp (translate_ae hh v f))
  refine (translate_ae hh (u+v) f).trans (Filter.EventuallyEq.trans ?_ he.symm)
  refine .of_forall fun x => congrArg f (funext fun i => ?_)
  exact congrArg x (add_assoc u v i)

theorem translate_norm (u : Site) (f : Hilbert q) (p : ℕ) :
    lpNorm (translate hh u f) p q.toMeasure = lpNorm f p q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae (translate_ae hh u f)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (Lp.memLp f).aestronglyMeasurable (shift_preserves hh u))

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

theorem translate_atom (hk : K.push q = q) (hh : Homogeneous q) (r : ℕ) (u : Site)
    (f : Hilbert q) :
    translate hh u ((source hk).slice cubes r f) = atom hk r u f :=
  Lp.ext ((translate_ae hh u _).trans (atom_comp hk hh r u f).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
