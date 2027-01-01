module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the marked scalar derivative before the subtraction of the
denominator. The polar transfer is used only at the empty inner shell. -/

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

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

namespace Engine

variable {E : Engine F B}

structure ScalarInput (E : Engine F B) (κ : Primitive.Control) (q J L K : ℝ) : Prop where
  polar : PolarPrice κ K
  shell : Laws F E.b E.U L E.c
  transfer : ∃ (W : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (T : ℝ),
    Stage κ F E.U F.A E.b (q/64) L J W O T
  small : 8*q ≤ 1
  gap : 4*E.b+34*E.u ≤ q
  prepared : ∀ v ∈ Icc E.d q, ∃ e, Count.Prepared (exp F.t) v J e F.A F.defect

theorem Valid.scalar_price (h : Valid E) (ha : ScalarInput E κ q J L K)
    (hf : PositiveSource f B) (hv : E.d ≤ v) (hq : 4*v ≤ q) :
    Paid (F.region 0 v) (F.site (F.blank q 0 f)) F.A (E.g.price.A*(J/v^3)) := by
  have hp := h.active.2.1
  have he : v ≤ q := by linarith only [hv,hq,hp]
  obtain ⟨_,ht⟩ := ha.prepared v ⟨hv,he⟩
  have hh := h.fine.extend hv (by linarith only [he,ha.small])
  exact pay_blank ht (hh.ready.extend hh.space hh.small) (hf.blank F q 0)
    (fun _ hx => blank_zero (hp.trans_le (hv.trans he)) (hx.trans hq) F f)

def scalarFee (E : Engine F B) (κ : Primitive.Control) (q J L K : ℝ) :=
  edgeCost E.g.price E.A J q +
    (E.markCost q (E.g.price.A*(J/E.d^3)) (E.g.price.A*(J/(q/4)^3)) +
      E.g.price.A*(K*L*J*E.b^(4*κ.δ)*(q/64)^(-(2+4*κ.δ))))

def scalarVariation (F : Frame) (q : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  read F f (F.mask q 0 f F.A) (F.field (F.blank q 0 (variation F (special i) f ω)))

theorem Valid.scalar (h : Valid E) (ha : ScalarInput E κ q J L K)
    (hf : Regular B E.D M f ω) (i : Fin 3) :
    |scalarVariation F q f ω i - E.centerAt q f ω i F.A| ≤ E.scalarFee κ q J L K := by
  have hu := h.active.1
  have hd := h.active.2.1
  have h₁ : 4*E.d ≤ q := by linarith only [hu,hd,h.inside,ha.gap]
  have hq : 0 < q := by linarith only [hd,h₁]
  have hp := h.scalar_price ha hf.source le_rfl h₁
  have hp₀ := h.scalar_price ha hf.source (by linarith only [h₁] : E.d ≤ q/4) (by linarith only)
  obtain ⟨W,O,T,ht⟩ := ha.transfer
  have hr := h.fine.extend (by linarith only [h₁,hd] : E.d ≤ q) ha.small
  have hy := scalar_inner (hr.ready.extend hr.space hr.small) hf.source ha.polar ht i
  have hm := h.mark hf ha.gap (by linarith only [ha.small,h.outer.unit] : q/4 ≤ E.D)
    hp hp₀ ha.shell i hy
  obtain ⟨_,hb⟩ := ha.prepared (q/2) ⟨by linarith only [h₁,hd],half_le_self hq.le⟩
  have hg := h.fine.extend (by linarith only [h₁,hd] : E.d ≤ q/2)
    (by linarith only [ha.small,hq])
  have he := edge_bill hb (hg.ready.extend hg.space hg.small) ha.small hf
    h.system.mesh.edge h.active.2.2 i
  have hw := test_mask h.fine.smooth hf.source.toCompactSource q hp.bounded
  have hv := hf.variation_compact E.g.price.free (special i)
  have hc : CompactSource (F.blank q 0 (variation F (special i) f ω)) := hv.sub (hv.removed ..)
  rw [blank_field E.g.price.free h.fine.smooth hf,
    hw.add (Frame.covered_field h.fine.smooth hc) he.bounded] at hm
  unfold scalarVariation scalarFee
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hm)
  rw [← sub_sub,sub_self,zero_sub,abs_neg]
  exact he.bound

end Engine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
