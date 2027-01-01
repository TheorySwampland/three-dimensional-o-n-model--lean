module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the far boundary contribution of the exchange integral in both endpoint charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
variable {δ C₀ : ℝ}

open Peak.Curvature (tendsto_atStep)
variable {M : ℝ}

theorem wide (s₀ : Scene hν hS hp) : Wide s₀ := by
  refine ⟨1/64,⟨by norm_num,by norm_num⟩,1,le_rfl,fun r hr => ?_⟩
  obtain ⟨E,hi'⟩ := constants s₀
  have hE := hi' hr (by norm_num)
  refine ⟨max 1 |outerCost E|,le_max_left ..,(late hE).mono ?_⟩
  intro z _ h M F w σ hσ x hx v hv
  obtain ⟨hh,ha,hb,hc⟩ := interval hr le_rfl h.2 hv (w := w) rfl
  have he := h.1.exterior hv.1 hh ha hb hc hσ hx
  have hs : 0 < s₀.size z := h.1.base.size
  have hi := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hσ.le (Source.quadratic_nonneg x))
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)
      (by positivity)) (exp_pos _).le) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
