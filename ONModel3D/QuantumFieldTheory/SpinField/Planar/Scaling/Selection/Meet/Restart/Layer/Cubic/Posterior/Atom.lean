module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Finite

/-! Transport a translated finite slice by acting on its
finite table. The complete potential uses all translations in the
fine cube and hence commutes with the same action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight

theorem word_act (g : Γ) (r : ℕ) (f : Hilbert q) (x : Site → A) :
    Layer.word hk r (U.operator g f) ((cubes.box r).restrict x) =
      Layer.word hk r f ((cubes.box r).restrict (U.act g x)) := by
  unfold Layer.word
  rw [U.operator_slice]
  cases r with
  | zero => rw [cubes.start,Sample.average_empty,Sample.average_empty,U.operator_mean]
  | succ n =>
    let w := Layer.word hk (n+1) f
    have ht : U.operator g ((source hk).slice cubes (n+1) f) =
        (Hilbert.tests q).expand (box n) (w ∘ U.pattern g n) := by
      rw [slice_eq hk (n+1) f]
      exact U.operator_expand g n w
    change (source hk).average (box n) ((box n).restrict x)
      (U.operator g ((source hk).slice cubes (n+1) f)) = w ((box n).restrict (U.act g x))
    rw [ht,Sample.average_expand _ (Subset.refl _),U.restrict_act]
    rfl

theorem operator_atom (g : Γ) (r : ℕ) (u : Site) (f : Hilbert q) :
    U.operator g (atom hk r u f) = atom hk r (U.site g u) (U.operator g f) := by
  apply Lp.ext
  refine (U.operator_ae g _).trans ?_
  refine ((U.preserves g).quasiMeasurePreserving.ae_eq_comp (atom_ae hk r u f)).trans ?_
  refine EventuallyEq.trans (.of_forall fun x => ?_) (atom_ae hk r (U.site g u) _).symm
  change Layer.word hk r f ((cubes.box r).restrict (Reference.shift u (U.act g x))) = _
  rw [U.act_shift,← U.word_act]

theorem onTest_potential (g : Γ) (n : ℕ) (f : regular hk) :
    U.onTest hk g (potential hk n f) = potential hk n (U.onTest hk g f) := by
  apply Subtype.ext
  rw [U.onTest_apply]
  simp only [potential,contribution,U.onTest_apply,map_sum]
  refine sum_congr rfl fun r _ => ?_
  exact sum_equiv (U.site g) (U.cube g _) fun u _ => U.operator_atom hk g r u f.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
