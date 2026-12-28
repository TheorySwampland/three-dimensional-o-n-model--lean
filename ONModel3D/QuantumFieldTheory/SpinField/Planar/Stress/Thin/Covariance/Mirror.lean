module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.HarmonicReflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Stationary.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Positive

/-! # Reflections acting on pairs of local scalar readings

The two mirrors in the real word data yield all three complex pair
inequalities by conjugating a diagonal mirror by a coordinate mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    shiftProbe shiftProbe_apply)
open scoped ComplexOrder

variable {N : ℕ+} {μ : FieldLaw N}

theorem stationary (h : Wick.MomentData μ) (b : SpinSpace N) :
    Stationary (fieldPair μ b) :=
  Scaling.Thermal.Length.stationary_of_moment_shift (fun x f => h.stationary x f) b

private def letter (b : SpinSpace N) (f : RealTest) : Wick.Word N :=
  ⟨1, fun _ => directionTest b f⟩

private theorem letter_read (b : SpinSpace N) (f : RealTest) (ω : SpinField.Field N) :
    (letter b f).read ω = ω (directionTest b f) := by
  exact Fin.prod_univ_one (fun _ => ω (directionTest b f))

private theorem flip_letter (w : Wick.Normal) (b : SpinSpace N) (f : RealTest)
    (ω : SpinField.Field N) :
    ((letter b f).flip w).read ω = ω (directionTest b (w.mirror.reflectTest f)) := by
  unfold Wick.Word.read
  refine Eq.trans (Fin.prod_univ_one (fun i => ω (((letter b f).flip w).test i))) ?_
  apply congrArg ω
  ext x : 1
  rfl

theorem reflect_pair (h : Wick.MomentData μ) (b : SpinSpace N) (w : Wick.Normal)
    (f g : RealTest) :
    fieldPair μ b (w.mirror.reflectTest f) g = fieldPair μ b f (w.mirror.reflectTest g) := by
  simpa only [Wick.wordPair,fieldPair,letter_read,flip_letter] using
    h.symmetry w (letter b f) (letter b g)

theorem both_reflected (h : Wick.MomentData μ) (b : SpinSpace N) (w : Wick.Normal)
    (f g : RealTest) :
    fieldPair μ b (w.mirror.reflectTest f) (w.mirror.reflectTest g) = fieldPair μ b f g := by
  rw [reflect_pair h b w]
  congr 1
  ext x
  simp only [FieldMirror.reflectTest_apply,w.mirror.reflect_involutive x]

theorem real_reflection (h : Wick.MomentData μ) (b : SpinSpace N) (w : Wick.Normal)
    {I : Type} [Fintype I] (c : I → ℝ) (f : I → RealTest)
    (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (hs : ∀ i x, w.mirror.level x ≤ 0 → f i x = 0) :
    0 ≤ ∑ i, ∑ j, c i * c j * fieldPair μ b (f i) (w.mirror.reflectTest (f j)) := by
  have hp (i) : (letter b (f i)).Positive w := by
    refine ⟨fun _ => hasCompactSupport_directionTest b (hf i), ?_⟩
    intro _ x hx
    change directionTest b (f i) x = 0
    rw [directionTest_apply,hs i x (w.mirror_level.symm ▸ hx),zero_smul]
  simpa only [Wick.wordPair,fieldPair,letter_read,flip_letter] using
    h.positive w I c (fun i => letter b (f i)) hp

theorem reflection (h : Wick.MomentData μ) (b : SpinSpace N) (w : Wick.Normal) :
    MirrorPositive (fieldPair μ b) w.mirror := by
  intro I _ c f hf hs
  refine complex_sum_nonneg (fun i j => fieldPair μ b (w.mirror.reflectTest (f i)) (f j))
    ?_ ?_ c
  · intro a
    simp only [reflect_pair h b w]
    exact real_reflection h b w a f hf hs
  · intro a d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (a j), reflect_pair h b w, fieldPair_symm]

theorem positive_diagonal (h : Wick.MomentData μ) (b : SpinSpace N)
    (i j : Fin 3) (hij : i ≠ j) :
    MirrorPositive (fieldPair μ b) (diagonalFieldMirror i j hij) := by
  intro I _ c f hf hs
  let t := coordinateFieldMirror j
  let m := diagonalFieldMirror i j hij
  let n := negativeDiagonalFieldMirror i j hij
  let g := fun k => t.reflectTest (f k)
  have hg (k : I) : HasCompactSupport (⇑(g k)) :=
    (hf k).comp_homeomorph t.reflect.toHomeomorph
  have hs' (k : I) (x : Point 2) (hx : n.level x ≤ 0) : g k x = 0 := by
    apply hs k
    change planeFlip j x i - planeFlip j x j ≤ 0
    simp only [planeFlip_apply, ite_eq_right hij, ↓reduceIte, sub_neg_eq_add]
    exact hx
  have he (k : I) : n.reflectTest (g k) = t.reflectTest (m.reflectTest (f k)) := by
    ext x
    change f k (t.reflect (t.reflect (m.reflect (t.reflect x)))) = f k (m.reflect (t.reflect x))
    rw [t.reflect_involutive _]
  have hp := reflection h b (.diagonal i j hij) I c g hg hs'
  refine hp.trans_eq (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
  change _ * (fieldPair μ b (n.reflectTest (g k)) (g l) : ℂ) = _
  rw [he]
  congr 2
  exact both_reflected h b (.axis j) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
