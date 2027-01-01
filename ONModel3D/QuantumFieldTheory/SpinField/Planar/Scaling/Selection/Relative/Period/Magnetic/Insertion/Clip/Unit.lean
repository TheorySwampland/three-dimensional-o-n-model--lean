module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Approach
import Mathlib.Tactic.Abel

/-! A test of mass one supported strictly inside each physical contact region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open MeasureTheory _root_.Metric
open Current.Multiple (radius_le_norm)
open Joint.Density.Annulus (Total)
open Weak (Approach)

def unitBall (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :=
  Metric.ball g.1 (F.pit N g / 2)

def unitTest (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :=
  (unitBall F N g).indicator (fun _ => (volume.real (unitBall F N g))⁻¹)

theorem unit_integrable (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    Integrable (unitTest F N g) :=
  (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

theorem unit_integral (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    ∫ y, unitTest F N g y = 1 := by
  have hp : 0 < F.pit N g := (resize (F.finer _) g).2.property
  have hv : 0 < volume.real (unitBall F N g) :=
    ENNReal.toReal_pos (measure_ball_pos volume g.1 (half_pos hp)).ne' measure_ball_lt_top.ne
  rw [unitTest,unitBall,integral_indicator_const _ measurableSet_ball,smul_eq_mul]
  exact mul_inv_cancel₀ hv.ne'

theorem support (h : unitTest F N g y ≠ 0) : radius (y-g.1) < F.pit N g := by
  have hz : y ∈ unitBall F N g :=
    Classical.byContradiction fun hn => h (Set.indicator_of_notMem hn _)
  rw [unitBall,mem_ball,dist_eq_norm] at hz
  exact (radius_le_norm _).trans_lt (by linarith only [hz])

theorem unit_total {J : Type} [CommRing J] [Algebra ℝ J] (F : Network.Flow.Frame κ)
    (N : Tuning κ) (g : Sphere) (x : J) :
    Total Set.univ (fun y => unitTest F N g y • x) x := by
  intro μ
  simp only [map_smul,smul_eq_mul,integrableOn_univ,setIntegral_univ,integral_mul_const,
    unit_integral,one_mul]
  exact ⟨(unit_integrable F N g).mul_const _,trivial⟩

def adjust (F : Network.Flow.Frame κ) (N : Tuning κ) (y : Point 2) (l : Mark.Leg) :=
  unitTest F N (l.1,l.2.1) y

theorem adjust_local (F : Network.Flow.Frame κ) (N : Tuning κ) (y : Point 2) :
    At F N y (adjust F N y) := fun _ h => (support h).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
