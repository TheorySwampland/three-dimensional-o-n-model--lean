module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Power.Given
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control the finite coefficients of the selected annular cut by the common image price. This also treats an input word containing the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

open Mobius.Table (coef clean_mono clean_tab inner_ball inner_mono cut mark run)
open Mobius.Table.Power (Works)
open Eliminate (low Label)
variable {a b P A₀ : ℝ} {m n : ℕ} {sys : Letter.Packet.Field.Radial.System Q Δ}

def Correction (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (k : Kit κ) (H : ℝ) : Prop :=
  ∀ {T : Table} {c : Point 2} {R M N : ℝ}, 0 < R → M ≤ N →
    T ∈ Clean (Ball c (R*unit)) → Moved hν S p Q Δ T c (R*unit) M →
    Replaced hν S p Q T (Ball c (R*unit)) N →
    Replaced hν S p Q (mark (normalizedKernel Q) Δ k c R T) (Ball c (R*unit)) (H*N)

variable [FiniteDimensional ℝ (low Q Δ P)] (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (f : κ → Label a b →₀ ℝ) (g : κ → Table.Outside →₀ ℝ)
local notation "k₀" => Mobius.Table.Power.Annular.kit e f g

theorem coefficient (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (sys : Letter.Packet.Field.Radial.System Q Δ) :
    ∃ D ≥ (0:ℝ), ∀ {T : Table} {M : ℝ}, T ∈ Clean (Ball 0 unit) →
      Moved hν S p Q Δ T 0 unit M →
      ∀ i, |coef (normalizedKernel Q) Δ (k₀).entry (k₀).outer i T| ≤ D*M := by
  obtain ⟨C,hC,hc⟩ := Table.state_limit hν
  let L := max 1 ‖Table.Power.Annular.reader e f g‖
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L*C,(mul_pos hL hC).le,?_⟩
  intro T M hT hm i
  have hu : Mobius.Inner 0 unit ⊆ Mobius.Inner 0 1 := inner_mono (by unfold unit; norm_num)
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto
    (Table.Power.Annular.coef_limit e f g sys hT i).abs ?_
  filter_upwards [(Table.nudge_limit hT).2,
    hc hS hp hQ sys hT hm (ε/L) (div_pos hε hL)] with j hj hn
  rw [Table.Power.Annular.coef_reader e f g sys.geometry.conformal (clean_mono hu hj) i]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.1,one_mul]
  refine ((Table.Power.Annular.reader e f g).le_opNorm _).trans
    ((mul_le_mul (le_max_right _ _) hn (norm_nonneg _) hL.le).trans_eq ?_)
  rw [mul_add,mul_div_cancel₀ ε hL.ne',mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
