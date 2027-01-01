module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Decomposition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Image

/-! An exterior tilt cancels from the small conditional mean before it is lifted to the large table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω I J Z : Type} [Fintype Ω] {p : Law Ω}
    {a : Ω → I} {b : Ω → J} {c : Ω → Z}
    {V W K F T : Ω → Direction} {k r : ℕ} {A B D H R S E L : ℝ}

theorem exterior (p : Law Ω) (ha : ∀ x y, a x = a y → V x = V y)
    (hk : ∀ x, constantCoeff (K x) = 1) (hv : ∀ x, constantCoeff (V x) = 1)
    (F : Ω → Direction) :
    conditional p.mass a (fun x => K x*V x) F = conditional p.mass a K F := by
  funext x
  have hw (y) : constantCoeff (K y*V y) = 1 := by rw [map_mul,hk,hv,mul_one]
  have hp : project univ p.mass a (fun x => K x*V x) x ≠ 0 := by
    intro he
    have hf := project_one p.positive hw a x
    rw [he,map_zero] at hf
    exact zero_ne_one hf
  apply mul_right_cancel₀ hp
  rw [normalize p.positive hw, project_mul p.mass K ha,
    ← mul_assoc, normalize p.positive hk, ← project_mul p.mass _ ha]
  congr 2
  funext y
  exact mul_right_comm ..

theorem lift_center {Γ : Type} [Fintype Γ] {q : Law Γ} {u : Ω → Γ} {z : Γ → I}
    {D R G : Γ → Direction} (h : ∀ HB, p.mean (HB ∘ u) = q.mean HB)
    (ha : ∀ x y, z x = z y → R x = R y)
    (hd : ∀ x, constantCoeff (D x) = 1) (hr : ∀ x, constantCoeff (R x) = 1) :
    centeredTest q z (fun x => D x*R x) G ∘ u = centeredTest p (z ∘ u) (D ∘ u) (G ∘ u) := by
  unfold centeredTest
  rw [conditional_pull h, exterior q ha hd hr]
  rfl

theorem lifted {Γ : Type} [Fintype Γ] {q : Law Γ} {u : Ω → Γ} {G : Γ → Direction}
    (h : ∀ HB, p.mean (HB ∘ u) = q.mean HB)
    (hg : BoundedJet q k r A G) : BoundedJet p k r A (G ∘ u) := by
  exact ((show Chain.Scale.Report.Gain.Carrier.Balance.Image p q u from
    Chain.Scale.Report.Gain.Carrier.Balance.Image.of_mean h).moment _).mpr hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
