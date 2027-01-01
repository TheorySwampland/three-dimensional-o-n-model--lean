module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical data entering one visit. The scalar price and the
fixed angular stage will be derived from the same tensor at every radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ} {r₀ : Rates}

open Insertion (Edge Entries)
open Selection.Speed (spacing)
variable {F : Frame} {w j e u v : ℝ} {U₀ : Raw}
    {Y₀ : Observable} {V₀ : Fin 3 → Observable}
    {i : ℕ} {t ξ α : ℝ}

structure Station (a : Record ν B κ) (s : Scales) (i : ℕ) (t α ξ : ℝ)
    (Y : Observable) (V : Fin 3 → Observable) (U : Raw) : Prop where
  layout : Layout a
  resolution : Resolution a s i t
  localize : ∀ u ∈ Icc (s.small i) 1,
    Local (chart ν t (s.small i) Y V) u U a.L a.c
  tensor : Entries (exp t) (s.small i/128) a.J (Count.corrected (spacing t) U Y)
  move : TranslatesPoint (chart ν t (s.small i) Y V) (s.small i) (a.K*exp (-(κ.c*s.deep i/2)))
  exterior : Outer (chart ν t (s.small i) Y V) (s.window i) (a.T*s.size i)
    (Count.corrected (spacing t) U Y)
  size : α ≤ a.fee
  sample : ∃ C L, (chart ν t (s.small i) Y V).PairWindow a.Λ (s.deep i) α ξ
    (s.small i) C s.e L
  access : (chart ν t (s.small i) Y V).NearExchange a.Λ (s.deep i) α (s.small i) a.exchange s.e
  cubic : CubicTensor U
  visit : ∃ (W : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (τ : ℝ),
    Primitive.Access κ ν W O τ ∧ τ ≤ t + log (128*s.gate i) ∧
      ∀ x ∈ Icc (t + log (128*s.gate i)) (t + log (s.hole i/64)), W x ∈ O

namespace Station

variable (h : Station a s i t α ξ Y₀ V₀ U₀)
include h

theorem system : System (chart ν t (s.small i) Y₀ V₀) a.g a.c U₀ (s.small i)
    (a.c.needed*s.small i) (s.region i) a.L (a.K*exp (-(κ.c*s.deep i/2)))
    a.J a.A a.H (κ.cost*exp (-(κ.c*s.deep i))) := by
  have hr := h.resolution
  have hl := h.layout
  have hh := h.localize _ ⟨le_rfl,by linarith only [hr.unit]⟩
  have hp := hh.laws.place
  have hb := hr.fine_grid Y₀ V₀
  have hu := (a.c.needed_le hp.aperture.1 le_rfl).2
  have hd := hb.extend (by linarith only [hu,hp.aperture.1] :
    s.small i/128 ≤ a.c.needed*s.small i) (by linarith only [hr.space,hr.last])
  obtain ⟨_,_,hw⟩ := h.sample
  exact ⟨⟨⟨hp,hd.ready.extend hd.space hd.small,le_rfl,hr.space,hr.last⟩,hd,hh.laws,h.move⟩,
    hb,h.tensor,hr.mesh hl.mesh hl.edge hl.mixed hp.fine Y₀ V₀,hl.slope,hh.prepared hw le_rfl le_rfl⟩

variable (hs : Arrangement s a.Λ C i)
include hs

theorem valid : (a.engine s i t Y₀ V₀ U₀).Valid := by
  have hr := h.resolution
  have hl := h.layout
  have hp := s.region_rate.positive i
  have hd : 10000000*s.region i ≤ s.gate i := by
    unfold Scales.region at hp ⊢
    linarith only [hp]
  have he := distance (F := chart ν t (s.small i) Y₀ V₀) hs.unit hr.time hr.depth hr.width hr.window
  refine ⟨h.system,⟨hl.exterior,he,h.exterior,hs.unit,?_,?_⟩,hl.screen,?_,?_,hr.screen,hd⟩
  · exact le_trans (le_add_of_nonneg_right zero_le_one) hs.space
  · exact (by linarith only [hr.window] : 2 ≤ s.window i)
  · exact (by linarith only [hs.space,hs.thin] : s.size i+34*s.small i ≤ s.window i)
  exact ⟨s.gate_rate.positive i,by
    change s.gate i ≤ s.window i
    linarith only [hs.special,hs.small,hr.window]⟩

theorem rule :
    Rule (a.engine s i t Y₀ V₀ U₀) a.Λ (s.deep i) α (a.budget s i) a.fee := by
  obtain ⟨A,L,hw⟩ := h.sample
  have hl := h.layout
  obtain ⟨h₁,h₂,_⟩ := hl.budget hs.unit
  refine ⟨h.valid hs,⟨ξ,A,s.e,L,hw⟩,h.size,hl.fee_pos,hl.fee,hl.source,h₁,fun u hu => ?_⟩
  exact (add_le_add (h.localize u hu).laws.count.coefficient le_rfl).trans (hl.count.trans h₂)

theorem scope :
    Scope (a.engine s i t Y₀ V₀ U₀) a.Λ (s.deep i) α (a.budget s i) a.fee
      (s.hole i) (s.magnetic i) (C*s.hole i) s.e a.exchange := by
  have hb := h.layout.source
  have hk := a.Λ.edge_pos
  exact ⟨h.rule hs,h.access,s.positive.le,
    (le_add_of_nonneg_right (by positivity)).trans (h.layout.budget hs.unit).1,hs.separate,
    hs.room,hs.margin,hs.outer,hs.inner,hs.central,hs.special,hs.split,hs.small⟩

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
