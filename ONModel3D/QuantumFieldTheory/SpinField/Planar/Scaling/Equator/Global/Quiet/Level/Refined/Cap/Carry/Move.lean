module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Enlarge

/-! Conjugating a local algebra by a vacuum-preserving motion transports both its real quarter rows and its exterior tests. -/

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

open UniqueCFT.Geometry.Wedge (conjugate_commutant)

def move (he : conjugate V D = B) (X : self D) : self B :=
  ⟨V.conjStarAlgEquiv X.val,by
    rw [← he]
    exact mem_conjugate.mpr (by rw [V.conjStarAlgEquiv.symm_apply_apply]; exact X.property.1),
    by rw [← map_star,X.property.2]⟩

def back (he : conjugate V D = B) (Y : self B) : self D :=
  ⟨V.conjStarAlgEquiv.symm Y.val,mem_conjugate.mp (show Y.val ∈ conjugate V D from he.symm ▸ Y.property.1),
    by rw [← map_star,Y.property.2]⟩

theorem move_quarter (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (he : conjugate V D = B)
    (hv : V Ω = Ω) (X : self D) : V (Row.quarter r t X) = Row.quarter u v (move he X) :=
  Scalar.test_move r t u v he hv X.property.1

theorem back_opposite (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (he : conjugate V D.commutant = B.commutant)
    (hv : V Ω = Ω) (Y : self B.commutant) :
    V (opposite r t (back he Y)) = opposite u v Y := by
  have hb : V.conjStarAlgEquiv (back he Y).val = Y.val := V.conjStarAlgEquiv.apply_symm_apply _
  have hz := Scalar.test_move t (by rwa [VonNeumannAlgebra.commutant_commutant]) v
    (by rwa [VonNeumannAlgebra.commutant_commutant]) he hv (back he Y).property.1
  rw [hb] at hz
  exact hz

theorem move_reads (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (he : conjugate V D = B) (hv : V Ω = Ω) (h : Twist.Price.Reads r t F x) :
    Twist.Price.Reads u v (F ∘ V.symm) (V x) := by
  intro Y
  have ho : conjugate V D.commutant = B.commutant := by rw [← conjugate_commutant,he]
  have hx : (back ho Y).val Ω = V.symm (Y.val Ω) := by
    change V.symm (Y.val (V Ω)) = _
    rw [hv]
  rw [← back_opposite r t u v ho hv Y,V.inner_map_map,← h,hx]
  simp only [response,Function.comp_apply,map_add,map_sub,V.symm_apply_eq.mpr hv.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
