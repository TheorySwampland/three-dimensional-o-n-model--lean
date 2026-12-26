module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Pull
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Fixed
import Mathlib.Tactic

/-! Spatial translation acts by a law-preserving layer homeomorphism.
It preserves the transfer kernel and commutes with internal symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open MeasureTheory
open scoped InnerProductSpace

variable {N L : ℕ+}

def translate (N : ℕ+) (y : Square L) : Layer N L ≃ₜ Layer N L where
  toFun s x := s (x + y)
  invFun s x := s (x - y)
  left_inv s := funext fun x => by simp
  right_inv s := funext fun x => by simp
  continuous_toFun := continuous_pi fun x => continuous_apply (x + y)
  continuous_invFun := continuous_pi fun x => continuous_apply (x - y)

theorem translate_apply (y : Square L) (s : Layer N L) (x : Square L) :
    translate N y s x = s (x + y) := rfl

theorem translate_zero (s : Layer N L) : translate N (0 : Square L) s = s :=
  funext fun x => by simp [translate_apply]

theorem translate_add (y z : Square L) (s : Layer N L) :
    translate N (y+z) s = translate N y (translate N z s) :=
  funext fun x => by simp [translate_apply,add_assoc]

theorem translate_preserving (N : ℕ+) (y : Square L) :
    MeasurePreserving (translate N y) (Vacuum.law N L) (Vacuum.law N L) := by
  let e := Equiv.addRight y
  have h := measurePreserving_piCongrLeft (fun _ : Square L => sphereLaw N) e.symm
  have he : ⇑(translate N y) = ⇑(MeasurableEquiv.piCongrLeft (fun _ => Spin N) e.symm) := by
    funext s x
    change s (e x) = _
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
      e.symm s (e x)).symm
  rw [he]
  exact h

theorem horizontal_translate (y : Square L) (s : Layer N L) :
    horizontal (translate N y s) = horizontal s := by
  unfold horizontal
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro x
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [translate_apply,Equiv.coe_addRight]
  rw [add_right_comm x]

theorem kernel_translate (β : ℝ) (y : Square L) (s t : Layer N L) :
    kernel β (translate N y s) (translate N y t) = kernel β s t := by
  rw [kernel,kernel,horizontal_translate,horizontal_translate]
  congr 3
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => rfl)

theorem rotates_translate (y : Square L) {g : GroupO N} {s t : Layer N L}
    (h : Rotates g s t) : Rotates g (translate N y s) (translate N y t) :=
  fun x => h (x+y)

theorem translate_turn (y : Square L) (g : GroupO N) (s : Layer N L) :
    translate N y (Vacuum.turn L g s) = Vacuum.turn L g (translate N y s) := rfl

theorem translate_commute (N : ℕ+) (β : ℝ) (y : Square L) :
    Commute (Vacuum.pullMap (translate N y)) (Vacuum.B N L β) :=
  Vacuum.pullMap_commute _ (translate_preserving N y) (kernel_translate β y)

theorem translate_eigen {β r : ℝ} (y : Square L) {f : Wave N L}
    (he : IsEigenfunction β r f) :
    IsEigenfunction β r (Vacuum.pullMap (translate N y) f) :=
  Vacuum.pull_eigen _ (translate_preserving N y) (kernel_translate β y) he

theorem translate_fixed {β r : ℝ} (y : Square L) {f : Wave N L}
    (h : IsVacuumValue N L β r) (he : IsEigenfunction β r f) :
    Vacuum.pullMap (translate N y) f = f :=
  Vacuum.fixed _ (translate_preserving N y) (kernel_translate β y) h he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
