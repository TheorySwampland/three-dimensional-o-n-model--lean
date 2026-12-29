module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition

/-! A translated slice is represented by an actual cylinder table.
The exhaustion starts at the empty set, so its report at radius r
uses the inclusion of that stage in the geometric box of radius r. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open StatisticalMechanics MeasureTheory Reference Reading Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

def word (r : ℕ) (f : Hilbert q) (x : ↥(cubes.box r) → A) :=
  (source hk).average (cubes.box r) x ((source hk).slice cubes r f)

def table (r : ℕ) (u : Site) (f : Hilbert q) (x : ↥(move u (box r)) → A) :=
  word hk r f (fun i => x (moveIndex u (box r)
    ⟨i.val,cubes.increase (Nat.le_succ r) i.property⟩))

def atom (r : ℕ) (u : Site) (f : Hilbert q) : Hilbert q :=
  (Hilbert.tests q).expand (move u (box r)) (table hk r u f)

theorem atom_ae (r : ℕ) (u : Site) (f : Hilbert q) :
    ⇑(atom hk r u f) =ᵐ[q.toMeasure]
      fun x => word hk r f ((cubes.box r).restrict (Reference.shift u x)) :=
  Terminal.evaluate_word q _ (table hk r u f)

theorem atom_zero (r : ℕ) (u : Site) : atom hk r u 0 = 0 := by
  simp only [atom,Tests.expand,table,word,map_zero,zero_smul,Finset.sum_const_zero]

theorem atom_fixed (r : ℕ) (u : Site) (f : Hilbert q) {i : Site}
    (hi : i ∉ move u (box r)) :
    LocalTest.condition q i (atom hk r u f) = atom hk r u f :=
  LocalTest.condition_expand hi _

theorem atom_local (r : ℕ) (u : Site) (f : Hilbert q) {N : ℕ}
    (hu : move u (box r) ⊆ box N) :
    (source hk).localize (cubes.box (N+1)) (atom hk r u f) = atom hk r u f :=
  (source hk).localize_expand (T := cubes.box (N+1)) hu _

theorem slice_eq (r : ℕ) (f : Hilbert q) :
    (source hk).slice cubes r f = (Hilbert.tests q).expand (cubes.box r) (word hk r f) := by
  obtain ⟨a,ha⟩ := (source hk).slice_expand cubes r f
  change _ = (source hk).projection (cubes.box r) ((source hk).slice cubes r f)
  rw [← (source hk).localize_apply]
  rw [ha]
  exact ((source hk).localize_expand (show cubes.box r ⊆ cubes.box r from le_rfl) a).symm

theorem atom_origin (r : ℕ) (f : Hilbert q) :
    atom hk r 0 f = (source hk).slice cubes r f := by
  apply Lp.ext
  refine (atom_ae hk r 0 f).trans ?_
  rw [slice_eq hk r f]
  have hz (x : Site → A) : Reference.shift 0 x = x := by
    funext j
    exact congrArg x (zero_add j)
  simp_rw [hz]
  exact (Terminal.evaluate_word q (cubes.box r) (word hk r f)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
