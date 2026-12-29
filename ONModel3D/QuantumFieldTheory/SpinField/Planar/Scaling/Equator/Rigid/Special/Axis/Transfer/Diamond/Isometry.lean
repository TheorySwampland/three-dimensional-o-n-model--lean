module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Shift
import UniqueCFT.Conformal.Modular.Covariance

/-! The two null motions recenter a diamond using the given wedge kinematics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open UniqueCFT.Modular (localSpace_covariant)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Geometry.Wedge (Motion ofSpaceTime shifted nullMove isOpen_shifted conjugate conjugate_mul)
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Geometry.Sector (cone isOpen_cone)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E}

/-- Move forward by (a) using the two vacuum-preserving null motions. -/
def recenter (K : Kinematics G) (H : Vacuum.Shift G) (a : ℝ) : Motion E :=
  K.weyl.vertical a * H.op a

theorem recenter_vacuum (K : Kinematics G) (H : Vacuum.Shift G) (a : ℝ) :
    recenter K H a G.vacuum = G.vacuum := by
  change K.weyl.vertical a (H.op a G.vacuum) = _
  rw [H.vacuum,K.vacuum_vertical]

private theorem recenter_region (a : ℝ) (O : Region) :
    nullMove 0 0 a '' shifted (a,0,0) (shifted (ofSpaceTime a 0 0) O) = O := by
  let d : UniqueCFT.Geometry.Wedge.Point := (0,0,a)
  have hmove (x : UniqueCFT.Geometry.Wedge.Point) : nullMove 0 0 a x = x+d := by
    ext <;> simp [nullMove,d]
  have hadd : ((a,0,0) : UniqueCFT.Geometry.Wedge.Point) + ofSpaceTime a 0 0 = d := by
    ext <;> simp [ofSpaceTime,d]
  have hmem (x : UniqueCFT.Geometry.Wedge.Point) :
      x ∈ shifted (a,0,0) (shifted (ofSpaceTime a 0 0) O) ↔ x+d ∈ O := by
    change (x+(a,0,0))+ofSpaceTime a 0 0 ∈ O ↔ x+d ∈ O
    rw [add_assoc,hadd]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [hmove]
    exact (hmem y).mp hy
  · intro hx
    refine ⟨x-d,(hmem _).mpr ?_,?_⟩
    · rwa [sub_add_cancel]
    · rw [hmove,sub_add_cancel]

theorem recenter_image (K : Kinematics G) (H : Vacuum.Shift G) (a : ℝ) (O : Region) (ho : IsOpen O) :
    conjugate (recenter K H a) (G.net.alg (shifted (ofSpaceTime a 0 0) O)) = G.net.alg O := by
  have hs := isOpen_shifted ho (ofSpaceTime a 0 0)
  rw [recenter,conjugate_mul,H.image a _ hs,K.vertical_image a _ (isOpen_shifted hs _),recenter_region]

theorem recenter_mem (K : Kinematics G) (H : Vacuum.Shift G) {a b : ℝ} (h : 0 < a+b) (x : E) :
    x ∈ physicalDiamond G a b ↔
      recenter K H a x ∈ Vacuum.network G (cone (vertical (a+b))) := by
  let O := cone (vertical (a+b))
  have he := localSpace_covariant (recenter K H a) (G.net.alg (shifted (ofSpaceTime a 0 0) O)) G.vacuum x
  rw [recenter_image K H a O (isOpen_cone _),recenter_vacuum] at he
  simpa only [physicalDiamond,Vacuum.network,diamond_image h,O] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
