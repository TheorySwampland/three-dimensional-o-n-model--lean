module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both moving increments vanish in the inner guard of the tensor and
outside its source neighbourhood. -/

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

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

def Annular (F : Frame) (u : ℝ) (w : Site) (G : Point 2 → ℝ) :=
  ∀ x, G x ≠ 0 → u/2 < dist x (F.position w) ∧ dist x (F.position w) < 5*u

theorem Annular.sub {G₁ G₂ : Point 2 → ℝ} (ha : Annular F u w G₁) (hb : Annular F u w G₂) :
    Annular F u w (G₁-G₂) := by
  intro x hx
  by_cases he : G₁ x = 0
  · exact hb x fun hg => hx (by rw [Pi.sub_apply,he,hg,sub_zero])
  exact ha x he

theorem cutoff_step (hu : 0 < u) (he : 128*e ≤ u) (hy : dist y x ≤ e) (hp : ‖p‖ ≤ e)
    (hx : cutStep u (q-y) p ≠ 0) :
    u/2 < dist x q ∧ dist x q < 5*u := by
  have h₁ := dist_triangle q x y
  have h₂ := dist_triangle q y x
  rw [dist_comm x y,dist_comm q x,dist_eq_norm q y] at h₁
  rw [dist_comm q x,dist_eq_norm q y] at h₂
  have h₃ := norm_add_le (q-y) p
  have h₄ := norm_sub_le (q-y+p) p
  rw [add_sub_cancel_right] at h₄
  constructor
  · by_contra! ht
    exact hx (by
      rw [cutStep,cut_one hu (by linarith only [h₁,h₃,ht,he,hp,hy,hu]),
        cut_one hu (by linarith only [h₁,ht,he,hy,hu]),sub_self])
  by_contra! ht
  exact hx (by
    rw [cutStep,cut_zero hu (by linarith only [h₂,h₄,ht,he,hp,hy,hu]),
      cut_zero hu (by linarith only [h₂,ht,he,hy,hu]),sub_self])

theorem jump_annular (hu : 0 < u) (hl : 128 ≤ u*exp F.t) (hz : ‖z‖ ≤ 1) :
    Annular F u w (jump F u w z f) := fun x hx =>
  cutoff_step (y := x) hu (mesh_le hl) (by rw [dist_self]; exact (mesh_pos F).le)
    (mesh_shift F hz) (fun ht => hx (by rw [jump,ht,mul_zero]))

theorem rounded_annular (hu : 0 < u) (hl : 128 ≤ u*exp F.t) (hz : ‖z‖ ≤ 1) :
    Annular F u w (rounded F u w z f) := fun x hx =>
  cutoff_step hu (mesh_le hl) (mesh_offset F x)
    (mesh_shift F hz) (fun ht => hx (by rw [rounded,ht,mul_zero]))

theorem Annular.covers (h : Annular F u q₀.x G) (hq : F.Fits q₀ (u/2))
    (hu : 0 < u) : F.CoversField G (F.region q₀.x u \ q₀.guard) := by
  intro x hx z hz
  obtain ⟨hi,ho⟩ := h x hx
  refine Finset.mem_sdiff.mpr ⟨(F.moved_iff ..).mpr ?_,fun he => hi.not_ge ?_⟩
  · have hm : F.ρ + exp (-F.t) ≤ u/2 :=
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (exp_pos _).le)).trans hq
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (Nat.le_ceil _)
    refine (dist_triangle _ x _).trans ?_
    linarith only [ho,hz,hm,hu]
  rw [dist_comm] at hz
  exact (dist_triangle _ (F.position z) _).trans
    ((add_le_add hz le_rfl).trans ((add_comm ..).le.trans (hq.close he)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
