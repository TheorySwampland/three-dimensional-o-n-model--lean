module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Design
import Mathlib.Tactic.Linarith

/-! The auxiliary-plan inputs for both finite-volume radius units, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable {ν : State} {α A E C D γ : ℝ} {J : ℕ} {d : Rate}

/-- One exponent and one constant control all rows up to the chosen outer radius. -/
structure UniformGrowth (α C : ℝ) : Prop where
  pos : 0 < α
  small : α ≤ 1/8
  constant : 1 ≤ C
  row : ∀ (β : ℝ) (ν : State), Row β ν → ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 →
    Scale.Growth β ν α C R

def Reserve.finite (a : Reserve α J) (A : ℝ) (d : Rate) (l : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State), ∀ {n B i : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
    0 < B → (g.R:ℝ) * Thermal.m β ≤ 1 → Range d l M δ m → u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n) → t.Matches a A i →
    1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteEstimate g G k u d.C d.α

theorem probes (b : Bridge.Calibrated E C γ) (ht : Current.BoundedTwist)
    (hc : ∀ (β : ℝ) [Coupling β], FiniteCover β D 3) (hd : 0 ≤ D) (hd' : Problem.constant D E C γ ≤ d.C)
    (h : UniformGrowth α A) (a : Reserve α J) (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (hp : 1/(d.p:ℝ) ≤ a.γ) (hu : 26*a.β ≤ d.α) (l : ℕ)
    (hsub : Reserve.finite a A d l) :
    ∀ᶠ m : ℝ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν →
      ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B),
      0 < B → (g.R:ℝ) * Thermal.m β ≤ 1 → Range d l M δ m → (Shell.Problem.probes β g) ν d 4 2 := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((prepare ht h.pos A a hh hf (Bridge.exponent (d.p+1) (4+1)) 343).and
      (hsub.and (eventually_ge_atTop (((343:ℕ):ℝ)+343))))
  filter_upwards [eventually_ge_atTop z] with m hm
  intro β ν _ hν n B M δ g hb hmass h₀ k u hv G i
  have b := b β ν hν
  have hc := hc β
  have hB := Length.window_mono (Length.in_band hν.band) g.unit_le hmass
  let N := Ramp.ratio g.R i
  intro _ _ he ht' hr
  have hn : m ≤ N := h₀.base.trans (h₀.lower.trans ht')
  obtain ⟨hc',hs,hl⟩ := hz N (hm.trans hn)
  obtain ⟨T,hT,hJ⟩ := g.rect
  obtain ⟨t,hx,hw,ha⟩ := hc' β ν (i := i) G G T (h.row β ν hν g.R hmass) hmass hT rfl
    (a.bound he G.width_pos hp) le_rfl le_rfl
  have hw' : t.W G g.J ⊆ G.middle := Geometry.region_middle
  have hs' : ∀ x ∈ t.W G g.J, ∀ y ∈ g.J ∪ G.P, 3*(N^(-(4*t.β))*g.R) ≤ dist x y :=
    fun x hx y hy => (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  have hm' : 4*t.β * ((3:ℕ) + 3 : ℝ) + 2 / d.p ≤ d.α := by
    rw [hx.clearance]
    exact a.room hp hu
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hprice := (Shell.Problem.auxiliary_price g) b hc hd hd' hb hB h₀ k hv G ht' hw' h₁ h₂ h₃ hm' hs'
  have hevent := (Shell.Problem.auxiliary_event g) b hc hd hd' hb hB h₀ k hv G ht' hw' h₁ h₂ h₃ hm' hs'
  obtain ⟨p,hp',ha'⟩ := t.auxiliary g G k u hb he.two hw hprice hevent
    (hs β ν g t G k u hb hmass h₀ hv hx hw ht' hr)
  refine ⟨_,inferInstance,p,?_,?_,fun _ => measurable_of_countable _,
    fun _ => (Set.to_countable _).measurableSet,fun _ => (Set.to_countable _).measurableSet⟩
  · rw [ha']
    exact t.count G T hT hl hJ
  · rw [hp',ha',hJ]
    exact ha g.Λ g.room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
