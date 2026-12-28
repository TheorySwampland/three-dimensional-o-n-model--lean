module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cost
import Mathlib.Tactic.Linarith

/-! The auxiliary-plan inputs for both finite-volume radius units.
Old readings are retained in the true candidate cost and the event test.
All gap and block choices use the same dyadic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable {ν : State} {α A E C D γ : ℝ} {J : ℕ} {d : Rate}

def Reserve.finite (a : Reserve α J) (ν : State) (A : ℝ) (d : Rate) (l : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {n B i : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
    0 < B → Range d l M δ m → u ∈ cube (Fin n) → t.Matches a A i →
    1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteEstimate g G k u d.C d.α

theorem probes (b : Bridge.Calibration ν E C γ) (ht : Current.BoundedTwist)
    (hc : FiniteCover D 3) (hd : 0 ≤ D) (hd' : Problem.constant D E C γ ≤ d.C)
    (h : Growth ν α A) (a : Reserve α J) (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (hp : 1/(d.p:ℝ) ≤ a.γ) (hu : 26*a.β ≤ d.α) (l : ℕ)
    (htr : a.transits ν (Bridge.exponent (d.p+1) (4+1))) (hsub : a.finite ν A d l) :
    ∀ᶠ m : ℝ in atTop, ∀ {n B : ℕ} {M δ : ℝ} (g : Problem n M δ m B),
      0 < B → Range d l M δ m → g.probes ν d 4 2 := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((prepare ht h a hh hf _ 343 htr).and
      (hsub.and (eventually_ge_atTop (((343:ℕ):ℝ)+343))))
  filter_upwards [eventually_ge_atTop z] with m hm
  intro n B M δ g hb h₀ k u hv G i
  let N := ratio g.R i
  intro _ _ he ht' hr
  have hn : m ≤ N := h₀.base.trans (h₀.lower.trans ht')
  obtain ⟨hc',hs,hl⟩ := hz N (hm.trans hn)
  obtain ⟨T,hT,hJ⟩ := g.rect
  obtain ⟨t,hx,hw,ha⟩ := hc' (i := i) G G T hT rfl
    (a.bound he G.width_pos hp) le_rfl le_rfl
  have hw' : t.W G g.J ⊆ G.middle := Geometry.region_middle
  have hs' : ∀ x ∈ t.W G g.J, ∀ y ∈ g.J ∪ G.P, 3*(N^(-(4*t.β))*g.R) ≤ dist x y :=
    fun x hx y hy => (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  have hm' : 4*t.β * ((3:ℕ) + 3 : ℝ) + 2 / d.p ≤ d.α := by
    rw [hx.clearance]
    exact a.room hp hu
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  have hprice := g.auxiliary_price b hc hd hd' hb h₀ k hv G ht' hw' h₁ h₂ h₃ hm' hs'
  have hevent := g.auxiliary_event b hc hd hd' hb h₀ k hv G ht' hw' h₁ h₂ h₃ hm' hs'
  obtain ⟨p,hp',ha'⟩ := t.auxiliary g G k u hb he.two hw hprice hevent
    (hs g t G k u hb h₀ hv hx hw ht' hr)
  refine ⟨_,inferInstance,p,?_,?_,fun _ => measurable_of_countable _,
    fun _ => (Set.to_countable _).measurableSet,fun _ => (Set.to_countable _).measurableSet⟩
  · rw [ha']
    exact t.count G T hT hl hJ
  · rw [hp',ha',hJ]
    exact ha g.Λ g.room

theorem probes_mono {n B q : ℕ} {M δ m K K' : ℝ} {g : Problem n M δ m B}
    (hk : K ≤ K') (h : g.probes ν d q K) : g.probes ν d q K' := by
  intro k u hu G j _ hq he ht hr
  obtain ⟨Ω,inst,p,hc,hb,h₁,h₂,h₃⟩ := h k u hu G j hq he ht hr
  refine ⟨Ω,inst,p,hc,⟨hb.finite,hb.bound.trans ?_⟩,h₁,h₂,h₃⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk
    (pow_nonneg (by linarith only [he.two]) _)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
