module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Total
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of background moves the center mask from the partition
function into the test. Positivity of the source makes this contractive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

theorem mask_read (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ) (X Y : Observable) :
    read F f (F.mask u 0 f X) Y = F.read f (F.blank u 0 f) (Y*X) := by
  rw [Frame.blank,Frame.read_replace (k := f) hρ (hf.sub (hf.removed F u 0)).integrable hf.integrable,
    sub_right_comm f _ f,sub_self,zero_sub,mul_assoc,read,Frame.mask]
  rfl

theorem mask_mean (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ) (X Y : Observable) :
    read F f (F.mask u 0 f X) Y =
      (F.mass (F.blank u 0 f) / F.mass f) * read F (F.blank u 0 f) X Y := by
  have hp : 0 < F.mass (F.blank u 0 f) := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight hρ (hf.sub (hf.removed F u 0)))
  rw [mask_read hρ hf]
  change _ = _ * F.read (F.blank u 0 f) (F.blank u 0 f) (Y * X)
  unfold Frame.read
  rw [div_mul_div_comm,mul_comm (F.mass _),mul_div_mul_right _ _ hp.ne']

theorem Bill.restore (h : Bill F (F.blank u 0 f) X Y K)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hf : PositiveSource f B) :
    Bill F f (F.mask u 0 f X) Y K := by
  have hg := hf.blank F u 0
  have hp : 0 < F.mass f := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight hρ hf.toCompactSource)
  have hq : 0 < F.mass (F.blank u 0 f) := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight hρ hg.toCompactSource)
  have hl := Frame.mass_mono hν hρ hg.toCompactSource hf.toCompactSource hg.nonneg
    (Frame.blank_le hf.nonneg F u 0)
  refine ⟨h.bounded,?_⟩
  rw [mask_mean hρ hf.toCompactSource,abs_mul,abs_of_pos (div_pos hq hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr hl)).trans h.bound

theorem mask_bounded (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ)
    (hx : IsBoundedObservable X) : IsBoundedObservable (F.mask u 0 f X) := by
  have hc := hf.removed F u 0
  exact hx.mul (Frame.covered_weight hρ
    (f := -F.removed u 0 f) ⟨hc.integrable.neg,hc.compact.neg⟩)

theorem test_mask (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ)
    (hx : IsBoundedObservable X) : Test F f (F.mask u 0 f X) :=
  ⟨mask_bounded hρ hf u hx,Frame.covered_weight hρ hf⟩

theorem mask_vacant (hu : 0 < u) (h : ∀ x, ‖x‖ ≤ 4*u → f x = 0)
    (F : Frame) (X : Observable) : F.mask u 0 f X = X := by
  have he : F.removed u 0 f = 0 := by
    funext x
    rw [Frame.removed,Frame.position_zero,sub_zero,Pi.zero_apply]
    rcases le_total ‖x‖ (4*u) with hh|hh
    · rw [h x hh,zero_mul]
    rw [cut_zero hu hh,mul_zero]
  funext s
  simp [Frame.mask,Frame.weight,he,Frame.field]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
