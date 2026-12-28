module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Stair
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate

/-! The initial field table and every site-independent block
update replicate the full conditional probability row by physical
translation. A second-moment bound at the origin therefore holds
at every lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory StatisticalMechanics PhaseDiagram Critical Layer.Match Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Layer.Band.Tree (combine child)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype A] {L m : ℕ} {ν : ProbabilityMeasure Ω}

def Repeated (L : ℕ) (X : Ω → Site → Law A) : Prop :=
  ∀ σ i, X σ i = X (shift (center 0 L i) σ) 0

theorem ideal (ν : ProbabilityMeasure Ω) (ψ : RealTest) (f : I → RealTest)
    (R : Tag.Vector I → Law A) (hR : ∀ a, Continuous fun x => (R x).mass a)
    (e : Tag.Gain) (freq : ℝ) (L : ℕ) :
    Repeated L (Tag.ideal ν ψ f R hR e freq L).read := by
  intro σ i
  have he (τ : Ω) : shift (center 0 L 0) τ = τ := by
    funext x
    simp only [shift,center,smul_zero,zero_add]
  refine congrArg (Tag.channel e R freq) (funext fun k => ?_)
  simp only [Stair.readings,Stair.field,he]

variable {X : Ω → Site → Law A} {P Q : Sensor A 0 L}
    {K : Site → Word A m → Law A}

theorem Repeated.push (h : Repeated L X) (hK : ∀ i, K i = K 0) :
    Repeated (combine m L) (fun σ => Tree.push K (X σ)) := by
  intro σ i
  have he (d : ↥(box m)) :
      X σ (child m i d) = X (shift (center 0 (combine m L) i) σ) (child m 0 d) := by
    rw [h σ (child m i d),h (shift _ σ) (child m 0 d),Stiffness.Stem.shift_shift,
      Draw.center_child,Draw.center_child]
    simp only [center,smul_zero,zero_add]
  simp only [Tree.push,he,hK i]

theorem Repeated.iterate (h : Repeated L P.read) (hK : ∀ i, K i = K 0) (n : ℕ) :
    Repeated (combine (Tree.extent m n) L) (Tree.iterate K P n).output.read := by
  have he : (Tree.iterate K P n).output.read = fun σ => (Tree.push K)^[n+1] (P.read σ) :=
    funext fun σ => Tree.iterate_read _ _ _ _
  rw [he]
  clear he
  induction n with
  | zero => exact h.push hK
  | succ n ih =>
    simp only [Tree.extent,Tree.combine_assoc,Function.iterate_succ_apply' _ (n+1)]
    exact ih.push hK

theorem Repeated.distance (hp : Repeated L P.read) (hq : Repeated L Q.read)
    (i : Site) (σ : Ω) : P.distance Q i σ = P.distance Q 0 (shift (center 0 L i) σ) := by
  rw [Sensor.distance,Sensor.distance,hp σ i,hq σ i]

theorem Repeated.square (hp : Repeated L P.read) (hq : Repeated L Q.read)
    (hν : IsTranslationInvariant ν) (i : Site) :
    (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) =
      ∫ σ, (P.distance Q 0 σ)^2 ∂ν.toMeasure := by
  simp_rw [hp.distance hq i]
  exact Stiffness.Stem.integral_shift hν _ ((P.distance_test Q 0).1.pow_const 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
