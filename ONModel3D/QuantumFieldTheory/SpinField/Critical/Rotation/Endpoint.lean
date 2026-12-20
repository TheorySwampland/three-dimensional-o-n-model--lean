module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleExtension
public import NonzeroQFT.AngularSortedStripGram

/-! Opposite rotations of a reflected pair give exactly the same
labelled Gram value as a common angle at their midpoint. This only
uses the previous even order at configurations in the ordered chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror planeConfigRotation planeRotation rotationConfigEquiv_apply
    reflectedAppend_opposite_planeRotation AngularOrderedSplit)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i j : Fin 3} {k : ℕ}
  {h : Reflected M (coordinateFieldMirror i)} {r : ℝ}

theorem reflect_symm (i : Fin 3) (x : Point 2) :
    (coordinateFieldMirror i).reflect.symm x = (coordinateFieldMirror i).reflect x := by
  apply (coordinateFieldMirror i).reflect.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,(coordinateFieldMirror i).reflect_involutive]

theorem mirrorPair_midpoint (hij : i ≠ j) (x : Config 2 k) (a b : ℝ) :
    let Y (t : ℝ) := planeConfigRotation i j hij t x
    mirrorPair i (Y a) (Y b) = planeConfigRotation i j hij ((b-a)/2)
      (mirrorPair i (Y ((a+b)/2)) (Y ((a+b)/2))) := by
  simpa only [mirrorPair,reflect_symm,show (a+b)/2 - (b-a)/2 = a by ring,
    show (a+b)/2 + (b-a)/2 = b by ring] using
      reflectedAppend_opposite_planeRotation hij x ((a+b)/2) ((b-a)/2)

theorem PointFamily.midpoint (V : PointFamily h K) (hi : PlaneInvariant K (2*k))
    (hij : i ≠ j) (l : Fin k → Fin N) (x : Config 2 k)
    (hp : ∀ t ∈ Ioo (-r) r, Positive i (planeConfigRotation i j hij t x))
    {a b : ℝ} (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    let F (t : ℝ) := V.vector k l (planeConfigRotation i j hij t x)
    ⟪F a,F b⟫_ℂ = ⟪F ((a+b)/2),F ((a+b)/2)⟫_ℂ := by
  rw [two_mul] at hi
  have hm : (a+b)/2 ∈ Ioo (-r) r := ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  let Y (t : ℝ) := planeConfigRotation i j hij t x
  dsimp only
  rw [V.gram _ _ (hp _ ha) (hp _ hb),V.gram _ _ (hp _ hm) (hp _ hm)]
  apply congrArg Complex.ofReal
  change K _ _ (mirrorPair i (Y a) (Y b)) = _
  have he := mirrorPair_midpoint hij x a b
  dsimp only at he
  rw [show mirrorPair i (Y a) (Y b) = _ from he]
  apply hi _ i j hij _ _ ((hp _ hm).pair (hp _ hm))
  rw [← he]
  exact (hp _ ha).pair (hp _ hb)

theorem PointFamily.angleGram (V : PointFamily h K) (hd : ChartDensity M K)
    (hi : PlaneInvariant K (2*k)) (hij : i ≠ j) (l : Fin k → Fin N) (x : Config 2 k)
    (hr : 0 < r) (hp : ∀ t ∈ Ioo (-r) r, Positive i (planeConfigRotation i j hij t x)) :
    AngleGram r (fun t => V.vector k l (planeConfigRotation i j hij t x)) := by
  refine ⟨hr,(V.continuous hd l).comp (continuous_config_angle hij x).continuousOn hp,?_⟩
  intro a ha b hb c hc d hd' he
  rw [V.midpoint hi hij l x hp ha hb,V.midpoint hi hij l x hp hc hd',he]

theorem AngleGram.reverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : ℝ → H} (hf : AngleGram r F) : AngleGram r (fun t => F (-t)) := by
  have hn : MapsTo (fun t => -t) (Ioo (-r) r) (Ioo (-r) r) :=
    fun _ ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨hf.pos,hf.continuous.comp continuous_neg.continuousOn hn,?_⟩
  intro a ha b hb c hc d hd he
  exact hf.hankel _ (hn ha) _ (hn hb) _ (hn hc) _ (hn hd) (by dsimp; linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
