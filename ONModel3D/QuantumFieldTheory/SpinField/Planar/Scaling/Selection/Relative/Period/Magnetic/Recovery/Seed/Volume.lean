module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Receiver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test

/-! The same exterior coordinates read the window density and its integrated column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (o : F.Tables)
    {x : (ι → ℝ) → Table.Map F.Tone}
    (h : Window F q u k S a) (hq : q < 1/2)
    (V : Values n (Mass F q)) (W : Fin k → Values n (Mass F q))

def volumeDensity (y : S) := (a.val^3)⁻¹ • pointMap h η hA hq W y V

theorem density_bound {C : ℝ} (hb : ∀ y, ‖pointMap h η hA hq W y‖ ≤ C) (y : S) :
    ‖volumeDensity hA η h hq V W y‖ ≤ ‖(a.val^3)⁻¹‖ * (C*‖V‖) := by
  rw [volumeDensity,norm_smul]
  exact mul_le_mul_of_nonneg_left (((pointMap h η hA hq W y).le_opNorm V).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) (norm_nonneg _)

theorem volume_read (hx : AnalyticAt ℝ x 0) (i : Receiver n F u) :
    listen (exteriorRead hn ψ hA hu η o x) i (h.column η hA hq V W) =
      ∫ y in S, listen (exteriorRead hn ψ hA hu η o x) i
        (onRegion (volumeDensity hA η h hq V W) y) := by
  let Q := exteriorRead hn ψ hA hu η o x
  let T := Local.exteriorTest hn ψ hA hu η o x i.1.val
  have he (Y) : listen Q i Y = i.2 (Local.read Y T) := by
    rw [listen,Recovery.probe_apply]
    exact congrArg i.2 (Local.read_exterior hn ψ hA hu η o hx i.1.val Y).symm
  refine (he _).trans (h.read_column η hA hq V W T i.2 _ ?_).2
  intro y
  rw [onRegion_apply _ _ y.property,volumeDensity,pointMap_apply,map_smul,smul_eq_mul,he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
