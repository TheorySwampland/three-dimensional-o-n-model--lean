module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Restore.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Share the physical tensor and both gate radii among the scalar mark,
the point mark and the denominator. The center need not use the same hole. -/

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

structure Engine (F : Frame) (B : ℝ) where
  g : Gauge F.ν B
  c : Costs F.ν
  U : Raw
  u : ℝ
  r : ℝ
  d : ℝ
  b : ℝ
  D : ℝ
  R : ℝ
  L : ℝ
  K : ℝ
  J : ℝ
  A : ℝ
  H : ℝ
  e : ℝ
  p : ℝ
  C : ℝ
  T : ℝ
  k : ℕ
  n : ℕ
  m : ℕ
  Z : ℝ

namespace Engine

variable {E : Engine F B}

structure Valid (E : Engine F B) : Prop where
  system : System F E.g E.c E.U E.u E.r E.d E.L E.K E.J E.A E.H E.e
  outer : Exterior F E.U E.D E.R E.p E.C E.T E.k E.n
  screen : Shield.Separation E.Z E.m
  width : E.D+34*E.u ≤ E.R
  center : E.b ∈ Ioc (0:ℝ) E.R
  resolution : (E.m:ℝ) ≤ F.ρ*exp F.t
  inside : 10000000*E.d ≤ E.b

def markCost (E : Engine F B) (q N N₀ : ℝ) :=
  wardCost E.g E.c E.u F.ρ E.r E.d E.L E.K E.J E.A E.H E.e
    (blankBound B E.D E.A q) ((E.Z+1)*N) E.R F.t +
    exteriorCost E.C E.p E.R E.D N₀ E.A E.T

def sheetAt (E : Engine F B) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  insertionGrid F (special i) E.u f ω (F.extent E.R) (outer F E.R - outer F E.b)

def centerAt (E : Engine F B) (q : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) (X : Observable) :=
  read F f (F.mask q 0 f X) (E.sheetAt (F.blank q 0 f) ω i)

theorem Valid.radius (h : Valid E) : F.ρ ≤ E.d ∧ E.d ≤ 1 := by
  have hr := h.system.contact.reach
  exact ⟨hr.ready.radius.trans (hr.ready.room.trans hr.grows),by linarith only [hr.small]⟩

theorem Valid.active (h : Valid E) : 0 < E.u ∧ 0 < E.d ∧ 0 < E.A :=
  ⟨h.system.contact.laws.place.aperture.1,h.system.fine.smooth.trans_le h.radius.1,
    zero_lt_one.trans_le h.system.mesh.large⟩

theorem Valid.sheet_bounded (h : Valid E) (hf : PositiveSource f B)
    (ω : Point 2 → ℝ) (i : Fin 3) : IsBoundedObservable (E.sheetAt f ω i) :=
  .finsetSum _ (fun w => (Frame.insert_bounded h.system.fine.smooth
    h.system.defect.scalar.bounded hf.toCompactSource E.u w ω).smul _) _

theorem inner_bounded (hl : Laws F E.b E.U L E.c) (i : Fin 3) :
    IsBoundedObservable (Rigid.Special.Source.Flux.field F E.U E.b i) := by
  exact (hl.special i).localize.scalar.bounded

variable {N₀ d₀ : ℝ}

theorem Valid.mark (h : Valid E) (hf : Regular B E.D M f ω)
    (hq : 4*E.b+34*E.u ≤ q) (hd₀ : d₀ ≤ E.D)
    (hp : Paid (F.region 0 E.d) (F.site (F.blank q 0 f)) X N)
    (hp₀ : Paid (F.region 0 d₀) (F.site (F.blank q 0 f)) X N₀)
    (hl : Laws F E.b E.U L E.c) (i : Fin 3)
    (hY : |read F f (F.mask q 0 f X) (Rigid.Special.Source.Flux.field F E.U E.b i)| ≤ K) :
    |read F f (F.mask q 0 f X) (F.field (variation F (special i) (F.blank q 0 f) ω)) -
      E.centerAt q f ω i X| ≤ E.markCost q N N₀ + K := by
  have hr := h.system.fine.smooth
  have hv := h.system.contact.laws.place.length
  have hb := h.outer.unit
  have hu := h.active.1
  have hA := h.active.2.2
  have hq' : 0 < q := by linarith only [h.center.1,hq,hu]
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have ht : 0 ≤ blankBound B E.D E.A q := by unfold blankBound; positivity
  obtain ⟨_,hg⟩ := hf.blank F h.system.mesh.edge hA hq'
  have hρ := h.radius.1.trans (h.radius.2.trans hb)
  have hc := core_of_paid E.g.price.free hr hv hg.source (hf.blank_support F q) hρ hd₀ hp₀
  have hm := mul_le_mul_of_nonneg_right h.radius.1 (exp_pos F.t).le
  have he := h.system.center hg h.outer ht hc (hf.blank_support F q) h.width h.center.1
    h.center.2 (fun _ hx => blank_zero hq' (hx.trans hq) F f) h.screen h.screen.pos.le
    (h.resolution.trans hm) (hv.trans hm) h.inside hp i
  have hw := test_mask hr hf.source.toCompactSource q hp.bounded
  have hh := (he.restore E.g.price.free hr hf.source).bound
  have h₁ := Frame.covered_field hr (hg.variation_compact E.g.price.free (special i))
  have h₂ := h.sheet_bounded hg.source ω i
  have h₃ := inner_bounded hl i
  change |read F f (F.mask q 0 f X) (F.field (variation F (special i) (F.blank q 0 f) ω) -
    (E.sheetAt (F.blank q 0 f) ω i - Rigid.Special.Source.Flux.field F E.U E.b i))| ≤
    E.markCost q N N₀ at hh
  rw [hw.sub (Z := E.sheetAt (F.blank q 0 f) ω i - Rigid.Special.Source.Flux.field F E.U E.b i)
    h₁ (h₂.sub h₃),hw.sub h₂ h₃] at hh
  unfold centerAt
  exact (abs_sub_le _ _ _).trans (add_le_add hh (by rwa [sub_right_comm,sub_self,zero_sub,abs_neg]))

end Engine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
