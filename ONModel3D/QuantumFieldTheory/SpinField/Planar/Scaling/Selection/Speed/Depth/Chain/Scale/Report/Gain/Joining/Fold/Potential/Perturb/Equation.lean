module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Truncate
import Mathlib.Tactic.Abel

/-! The evaluated perturbed jet has its marked forcing, a translation difference and two explicit higher order errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Actual.Update (Layers vary)
open Actual.Update.Power (centralMap center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s d n N k M : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

open Actual.Polynomial (nonlinear pieces)
open Actual.Jet (point)
open Meet.Reading (positive)
variable {p : ℕ → Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y : Jet.Field p) (F : Jet.Law A s) (V : Jet.Field p) (T : Jet.Law A s)

local notation "U₀" => point hκ hp Y F
local notation "V₀" => point hκ hp V T

def forcing (i D N : ℕ) (t a : ℝ) :=
  Polynomial.force hc hκ hp Y F N t i +
    a • (curve (fun n => source hc hκ hp Y F V T n i) N t +
      (drift hc (positive (hp i) hκ) (z := p (i+1)) D
        (curve (U₀ i) N t).1 (curve (V₀ i) N t).1,0))

theorem equation (i D N : ℕ) (hD : N ≤ D) (t a : ℝ) :
    let u := U₀ i
    let v := V₀ i
    let hq := positive (hp i) hκ
    let hz := positive (hp (i+1)) hκ
    let P := nonlinear hc hq hz s
    let Q := marked hc hq hz s
    pieces P D (curve u N t + a • curve v N t) - forcing hc hκ hp Y F V T i D N t a =
      t^(N+1) • (Polynomial.tail u P D N t + a • tail u v Q D N t) +
        a^2 • square hc hq hz s D (curve u N t) (curve v N t) a := by
  intro u v hq hz P Q
  have h₁ := Polynomial.error hc hκ hp Y F i D N hD t
  have h₂ := error hc hκ hp Y F V T i D N hD t
  dsimp only at h₁ h₂
  dsimp only [P,Q,u,v,hq,hz,forcing,Polynomial.force]
  rw [full,smul_add,smul_add,smul_add,smul_comm (t^(N+1)) a,← h₁,← h₂]
  simp only [smul_sub]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
