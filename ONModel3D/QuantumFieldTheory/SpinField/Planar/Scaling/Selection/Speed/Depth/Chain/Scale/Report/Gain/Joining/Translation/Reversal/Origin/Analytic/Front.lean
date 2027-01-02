module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite low templates share one budget. Recover the full exterior front at all radii using its covariance and the original finite transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (Covariant)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {κ : Type} [Fintype κ] {n : ℕ} {F G : Frame κ} (b : Book κ)
    (K : Point 2 → Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n)
    (D : Module.End (Jet ℂ n) (κ → Jet ℂ n)) {A R : ℝ}

local notation "J₀" => Jet ℂ n
local notation "U₀" => Network.Flow.Frame.unit
set_option maxHeartbeats 1600000

def frontRate (F : Frame κ) := ∑ i : κ, ∑ k, |F.ends.right i k|

theorem frontRate_nonneg (F : Frame κ) : 0 ≤ frontRate F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

def TemplateBound (F : Frame κ)
    (K : Point 2 → Space (Jet ℂ n) →ₗ[Jet ℂ n] Jet ℂ n)
    (D : Module.End (Jet ℂ n) (κ → Jet ℂ n)) (R A : ℝ) : Prop :=
  ∀ i j (k : Fin F.ends.count) (y : Point 2), R ≤ QFTInfra.Foundation.radius y →
    ∀ l : Fin (n+1), |remainder n l
      (K y (Mark.word J₀ (F.lowWord k)) * Book.entry D i j)| ≤
        A * (QFTInfra.Foundation.radius y)⁻¹^6

theorem fixed_front (he : F.ends = b.ends) (ha : 0 ≤ A)
    (h : TemplateBound F K D R A) (i j : κ) (l : Fin (n+1))
    (y : Point 2) (hy : R ≤ QFTInfra.Foundation.radius y) :
    |remainder n l (K y (b.front J₀ U₀ i) * Book.entry D i j)| ≤
      frontRate F * A * (QFTInfra.Foundation.radius y)⁻¹^6 := by
  let μ := (remainder n l).comp (LinearMap.mulRight ℝ (Book.entry D i j))
  change |μ (K y (b.front J₀ U₀ i))| ≤ _
  rw [Wall.front he U₀,map_sum,map_sum]
  have hh : ∑ k, |F.ends.right i k| ≤ frontRate F :=
    single_le_sum (s := univ) (f := fun z => ∑ k, |F.ends.right z k|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh ha) (by positivity)))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [map_smul,smul_eq_mul,← Algebra.smul_def,map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i j k y hy l) (abs_nonneg _)

theorem dilated_front (he : F.ends = b.ends) (ha : 0 ≤ A)
    (h : TemplateBound F K D R A) (hK : Covariant K)
    (i j : κ) (l : Fin (n+1)) (g : Flow.Sphere) (hg : g.1 = 0)
    (y : Point 2) (hy : R*g.2.val ≤ QFTInfra.Foundation.radius y) :
    |remainder n l (K y (b.front J₀ g i) * Book.entry D i j)| ≤
      frontRate F * A * g.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6 :=
  Translation.Interior.Exterior.front_scale b K
    ((remainder n l).comp (LinearMap.mulRight ℝ (Book.entry D i j))) i hK
    (fixed_front b K D he ha h i j l) g hg y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
