module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the origin is blank, its scalar is paid exactly as a masked
insertion. The error from varying the aperture costs a positive power. -/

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

open QFTInfra.LatticeMaximalCorrelation (shift_zero)

theorem pay_blank (h : Count.Prepared (exp F.t) d J e F.A F.defect)
    (hr : F.Ready P d) (hf : PositiveSource f B) (h₀ : ∀ x, ‖x‖ ≤ 4*d → f x = 0) :
    Paid (F.region 0 d) (F.site f) F.A (P.A * (J/d^3)) := by
  have hd := hr.positive
  have hp := hr.paid_terminal le_rfl hr.small hf h.scalar.bounded h.inner_scalar 0
  rw [shift_zero,mask_vacant hd h₀] at hp
  exact hp.mono (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr
    ((mul_comm ..).le.trans h.price)) P.wall.pos.le)

def edgeCost (P : Pricing ν B) (K J u : ℝ) :=
  3*(160*K*u) * (P.A*(J/(u/2)^3)*(expense (8*u)*P.C))

theorem paid_edge (h : Count.Prepared (exp F.t) (u/2) J e F.A F.defect)
    (hr : F.Ready P (u/2)) (hs : 8*u ≤ 1) (hf : Regular B D M f ω)
    (hk : Edge K) (hK : 0 < K) (i : Fin 3) :
    Paid (F.region 0 u) (F.site f) (F.mask u 0 f (F.A * F.field (edgeLeg u i f)))
      (edgeCost P K J u) := by
  have hu : 0 < u := by linarith only [hr.positive]
  have hc := hr.segment le_rfl le_rfl hr.small
  obtain ⟨_,hq⟩ := hc.fits le_rfl 0 h.scalar.bounded h.inner_scalar
  have hp := paid_small hq (hr.extend (half_le_self hu.le) hs) hf.source
    (edge_compact hf u i) (edge_annular F hu i f) (by positivity : 0 < 160*K*u)
    (edge_bound hf.source hk hK hu i)
  have he : F.A ∘ StatisticalMechanics.shift (0 : Site) = F.A := shift_zero F.A
  simp only [Hole.value,he,Hole.charge] at hp
  have hm : prediction F.A (Count.inner (exp F.t) (u/2)) ≤ J/(u/2)^3 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm ..).le.trans h.price)
  have hc := P.field.positive
  have ha := P.wall.pos
  refine hp.mono ?_
  unfold edgeCost expense
  gcongr

theorem edge_bill (h : Count.Prepared (exp F.t) (u/2) J e F.A F.defect)
    (hr : F.Ready P (u/2)) (hs : 8*u ≤ 1) (hf : Regular B D M f ω)
    (hk : Edge K) (hK : 0 < K) (i : Fin 3) :
    Bill F f (F.mask u 0 f F.A) (F.field (edgeLeg u i f)) (edgeCost P K J u) := by
  have hp := paid_edge h hr hs hf hk hK i
  refine ⟨Frame.covered_field hr.smooth (edge_compact hf u i),?_⟩
  have hm := Frame.paid_mean P.free hr.smooth hf.source.toCompactSource hf.source.nonneg hp
  rw [read,Frame.mask,← mul_assoc,mul_comm (F.field _) F.A]
  exact hm

theorem blank_field (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : Regular B D M f ω) (u : ℝ) (i : Fin 3) :
    F.field (variation F (special i) (F.blank u 0 f) ω) =
      F.field (F.blank u 0 (variation F (special i) f ω)) + F.field (edgeLeg u i f) := by
  have hg := hf.variation_compact hν (special i)
  have hc : CompactSource (F.blank u 0 (variation F (special i) f ω)) := hg.sub (hg.removed ..)
  rw [variation_blank hf]
  funext σ
  simp only [Frame.field,Pi.add_apply,add_mul,integral_add
    (Rigid.Special.Source.Insertion.point_integrable hρ hc.integrable σ)
    (Rigid.Special.Source.Insertion.point_integrable hρ (edge_compact hf u i).integrable σ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
