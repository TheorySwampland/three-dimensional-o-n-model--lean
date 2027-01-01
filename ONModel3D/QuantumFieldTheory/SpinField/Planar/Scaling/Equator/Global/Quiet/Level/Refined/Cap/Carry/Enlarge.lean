module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Opposite

/-! The adjoint of restriction transports a local quarter row to a larger algebra. All exterior observables of the larger algebra give exactly the original readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self opposite)
open Cap.Local (response)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set
open scoped Topology Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D M : VonNeumannAlgebra H} {Ω x y z : H} {V : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {F G : H → ℝ}

def widen (hi : D ≤ B) (X : self D) : self B :=
  ⟨X.val,hi X.property.1,X.property.2⟩

def enlarge (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) : H →L[ℂ] H :=
  (Nest.restrict hi r t u v).adjoint

theorem quarter_widen (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (X : self D) :
    enlarge hi r t u v (Row.quarter r t X) = Row.quarter u v (widen hi X) := by
  apply ext_inner_left ℂ
  intro a
  rw [enlarge,adjoint_inner_right]
  exact (Nest.read hi r t u v a _ X.property.1).symm

theorem exterior (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (X : self B.commutant) :
    Nest.restrict hi r t u v (opposite u v X) = opposite r t (widen (anti hi) X) := by
  refine (Nest.read hi r t u v _).unique fun Y hY => ?_
  rw [← inner_conj_symm (opposite u v X),← inner_conj_symm (opposite r t (widen (anti hi) X))]
  exact congrArg (starRingEnd ℂ) ((Gap.opposite u v
    (by rwa [VonNeumannAlgebra.commutant_commutant]) (hi hY) X.property.1).trans
    (Gap.opposite r t (by rwa [VonNeumannAlgebra.commutant_commutant]) hY
      (anti hi X.property.1)).symm)

theorem reads (hi : D ≤ B) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (h : Twist.Price.Reads r t F x) : Twist.Price.Reads u v F (enlarge hi r t u v x) := by
  intro Y
  rw [enlarge,adjoint_inner_left,exterior]
  exact h (widen (anti hi) Y)

theorem compose (hd : D ≤ M) (hi : M ≤ B)
    (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) (i : Cyclic M Ω) (j : Cyclic M.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (x : H) :
    enlarge hi i j u v (enlarge hd r t i j x) = enlarge (hd.trans hi) r t u v x := by
  apply ext_inner_right ℂ
  intro a
  rw [enlarge,enlarge,enlarge,adjoint_inner_left,adjoint_inner_left,adjoint_inner_left,
    Nest.compose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
