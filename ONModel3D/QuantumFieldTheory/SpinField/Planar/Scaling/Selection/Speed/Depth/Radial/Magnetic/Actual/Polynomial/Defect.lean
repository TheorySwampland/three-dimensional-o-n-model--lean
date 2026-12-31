module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Equation
import Mathlib.Tactic.Abel

/-! The adjoint defect at one index is a linear map on the row
at that index and the pair of its field and the following row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Interior (pairing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Update.Power (Pair)
open Reverse (Row)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {K : Channel (width m) A} {κ : ℝ} (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) {p : Letters A} (hp : Lower p κ)

set_option maxHeartbeats 1200000 in
def charge (s : ℕ) : Update.Layers A →ₗ[ℝ] Reverse.Row A s where
  toFun H := Interior.charge hc hκ (fun _ => hp) s (fun _ => H) 0
  map_add' H G := by
    apply LinearMap.ext
    intro f
    let V (U : Update.Layers A) := pairing hc (positive hp hκ) s f
      (Sensor.aggregate (combine s m) U)
    change V (H+G) = V H + V G
    unfold V
    rw [map_add,pairing,map_add,_root_.add_apply]
    rfl
  map_smul' c H := by
    apply LinearMap.ext
    intro f
    let V (U : Update.Layers A) := pairing hc (positive hp hκ) s f
      (Sensor.aggregate (combine s m) U)
    change V (c • H) = c • V H
    unfold V
    rw [map_smul,pairing,map_smul,_root_.smul_apply]
    rfl

def defect (s : ℕ) : Reverse.Row A s × Pair A s →ₗ[ℝ] Reverse.Row A s where
  toFun v := v.1 - v.2.2.comp (Reverse.predict hc hκ (fun _ => hp) s 0) - charge hc hκ hp s v.2.1
  map_add' v w := by
    have he (P : Module.End ℝ (Reverse.Test A s)) :
        (v.2.2+w.2.2).comp P = v.2.2.comp P + w.2.2.comp P := rfl
    simp only [Prod.fst_add,Prod.snd_add,map_add,he]
    abel
  map_smul' c v := by
    have he (P : Module.End ℝ (Reverse.Test A s)) :
        (c • v.2.2).comp P = c • v.2.2.comp P := rfl
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,he,RingHom.id_apply,smul_sub]

set_option maxHeartbeats 800000 in
theorem local_defect {q : ℕ → Letters A} (hq : ∀ i, Lower (q i) κ)
    (F : ℕ → Reverse.Row A s) (V : ℕ → Update.Layers A) (i : ℕ) :
    Interior.defect hc hκ hq F V i =
      defect hc hκ (hq i) s (F i,V i,F (i+1)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
