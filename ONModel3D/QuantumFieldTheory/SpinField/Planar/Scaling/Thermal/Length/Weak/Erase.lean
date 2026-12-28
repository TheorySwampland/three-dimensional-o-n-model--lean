module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Move

/-! Deleting the contracted vertex discards exactly the edges incident
to the contracted patch. Restoring that vertex adds at most the product
of the two pinned responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Ring.Patch (fixed oneRoot)
open Thermal.Ring (identify)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (g : Bridge.Graph V E)
    (S : Finset V)

theorem erased_le (i j : V) :
    response (identify g (oneRoot S)) erase (some i) (some j) ≤ response g 1 i j := by
  let G := identify g (oneRoot S)
  let H := identify g some
  let J := G.weaken erase
  have he : XY.angleWeight G.charge J 1 = XY.angleWeight H.charge J 1 := by
    funext z
    rw [XY.angleWeight,XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases hl : g.left e ∈ S
    · have hz : J e = 0 := by simp [J,G,Bridge.Graph.weaken,identify,oneRoot,hl,erase]
      rw [hz,zero_mul,zero_mul]
    by_cases hr : g.right e ∈ S
    · have hz : J e = 0 := by simp [J,G,Bridge.Graph.weaken,identify,oneRoot,hr,erase]
      rw [hz,zero_mul,zero_mul]
    have hq : G.charge e = H.charge e := by
      simp [G,H,identify,Bridge.Graph.charge,oneRoot,hl,hr]
    rw [hq]
  let p := XY.evaluation (some i) / XY.evaluation (some j)
  have hEq : XY.fourier G.charge J p = XY.fourier H.charge J p := by
    rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition,he]
  have hJ (e : E) : J e ≤ g.coupling e := by
    have h := G.weaken_mono erase_le e
    rw [Bridge.Graph.weaken_one] at h
    exact h
  have h := Ring.Lattice.Certificate.fourier_identify H (fun y => y.getD i) (some i) (some j) 1
  rw [pow_one,pow_one] at h
  rw [response,response_one,erase,erase,Real.sqrt_one,one_mul,one_mul]
  exact hEq.trans_le ((StatisticalMechanics.FixedCenter.Four.Word.fourier_mono H.charge
    (G.weaken_nonneg erase) hJ p).trans h)

theorem oneRoot_bound (i j : V) (hi : i ∉ S) (hj : j ∉ S) :
    response (identify g (oneRoot S)) 1 (some i) (some j) ≤
      response g 1 i j + fixed g j S * fixed g i S := by
  have ht : ∀ y : Option V, y ≠ none → erase y = 1 := by
    rintro (_|y) h
    · exact (h rfl).elim
    rfl
  have h := Loss.across (identify g (oneRoot S)) zero_le_one erase_nonneg erase_le ht
    (show 0 < (1 : Option V → ℝ) none from one_pos) (some i) (some j)
  rw [Pi.one_apply,div_one,mul_one,add_comm] at h
  have ha := response_eq_fixed g S i
  have hb := response_eq_fixed g S j
  rw [show oneRoot S i = some i from ite_eq_right hi] at ha
  rw [show oneRoot S j = some j from ite_eq_right hj] at hb
  rw [ha,hb] at h
  exact h.trans (add_le_add (erased_le g S i j) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
