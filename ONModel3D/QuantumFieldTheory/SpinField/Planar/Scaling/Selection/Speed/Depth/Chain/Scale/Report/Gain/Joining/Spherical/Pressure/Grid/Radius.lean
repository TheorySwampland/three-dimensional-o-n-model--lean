module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single radius controls all vacuum pressures regardless of the width and total number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Record
variable (q : Record n ha G)

open Reference Cost

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p c D H R C L : ℝ} {k : ℕ}
    (m : Gauge (canvas n ha) G E k b p c D H)

def Acceptable (A D R : ℝ) : Prop :=
  ∀ j > 0, ∀ x : Cell j, (zone A x).card * (2*(D*(5*R))) ≤ 1

theorem available (A D : ℝ) (hd : 0 ≤ D) :
    ∃ s > (0:ℝ), ∀ R, 0 < R → R ≤ s → Acceptable A D R := by
  obtain ⟨N,hN⟩ := neighborhood A
  let M := ((N:ℝ)+1)*10*(D+1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹,inv_pos.mpr hm,fun R hr hs j hj x => ?_⟩
  have he : (zone A x).card * (2*(D*(5*R))) = (((zone A x).card:ℝ)*10*D)*R := by ring
  rw [he]
  refine le_trans ?_ (mul_inv_cancel₀ hm.ne').le
  have h₁ : ((zone A x).card:ℝ) ≤ (N:ℝ)+1 :=
    (Nat.cast_le.mpr (hN j hj x)).trans (le_add_of_nonneg_right zero_le_one)
  unfold M
  gcongr
  linarith

theorem params (hr : 0 < R) (he : Acceptable A D R)
    (hc : Cauchy.price R (3/2*(D*(5*R))) ≤ C) (hl : 15*D ≤ L) :
    Space.Vacuum.Parameters (g := q.layer) (zone A) D R C L :=
  ⟨hr,he _ q.width,hc,hl⟩

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
