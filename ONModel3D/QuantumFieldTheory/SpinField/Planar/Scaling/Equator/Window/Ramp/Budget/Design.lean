module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sorted
import Mathlib.Tactic.Linarith

/-! Single-step comparison without a pre-existing white panel.
Product domination pays the rare-event budget for substitution, and
ordinary mean avoidance pays the comparison between the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian Filter
open Stress.Fixed.Construction.Displacement.Report


variable {ν : Channel.State} {c : Site} {r p q : ℕ} {C K E F γ N : ℝ}
    {J : Finset Site} {d : Rate} {g : Gap c r J}
    {Ω : Type} [MeasurableSpace Ω]

structure Design (hν : IsFreeBoundaryState betaChi ν) (p q : ℕ) (K : ℝ)
    (g : Gap c r J) (d : Rate) (N : ℝ) (Ω : Type) [MeasurableSpace Ω] where
  ρ : ProbabilityMeasure Ω
  W : Finset Site
  Y : Ω → Panel
  A : Ω → Finset Site
  inner : W ⊆ g.middle
  support : ∀ t, (Y t).Fits W (N^d.p)
  chosen : ∀ t, A t ⊆ W
  distance : ∃ h θ : ℝ, 0 < h ∧ h ≤ 1 ∧ 1 / h ≤ N ^ θ ∧ θ * p ≤ d.α ∧
    ∀ x ∈ W, ∀ y ∈ J ∪ g.P, h * r ≤ ‖x-y‖
  weight : ∀ i, Measurable (fun t => (Y t).weight i)
  mask : ∀ i, MeasurableSet {t | i ∈ (Y t).support}
  plan : ∀ i, MeasurableSet {t | i ∈ A t}
  count : ∀ t, ∃ B : Finset (Site × Site), J ∪ A t = B.biUnion Layer.rect ∧
    (B.card : ℝ) ≤ N^q
  avoidance : ∃ᶠ Λ in atTop, Bridge.Mean ν ρ g.left.band g.right.band (fun t => J ∪ A t)
    Λ r (K / N^(Bridge.exponent d.p q))

  substitute : (∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J g.P W σ) 0
      ∂ν.toMeasure) ≤ (d.C * N ^ d.α + 6) * Real.sqrt (ν.toMeasure.real B)) →
    Integrable (fun t => g.gain (White.table hν (boxSum ν r)) (Y t) (A t)) ρ.toMeasure ∧
      (∫ t, g.gain (White.table hν (boxSum ν r)) (Y t) (A t) ∂ρ.toMeasure) ≤
        d.C / (N ^ d.α) ^ 2 * (1 + Layer.cmi ν J g.P W)

variable {hν : IsFreeBoundaryState betaChi ν}

theorem Design.budget (t : Design hν p q K g d N Ω) (h : Cover ν C p)
    (hc : C ≤ d.C) (he : Ready d r g.width N) :
    Disjoint t.W J ∧ Layer.cmi ν ∅ (J ∪ g.P) t.W ≤ d.C * N ^ d.α ∧
    ∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J g.P t.W σ) 0 ∂ν.toMeasure) ≤
      (d.C * N ^ d.α + 6) * Real.sqrt (ν.toMeasure.real B) := by
  obtain ⟨l,θ,hl,hu,hs,ht,hv⟩ := t.distance
  have hn : 1 ≤ N := by linarith [he.two]
  have hn' : 0 < N := zero_lt_one.trans_le hn
  have hr : 0 < r := Nat.cast_pos.mp ((pow_pos hn' d.p).trans_le he.radius)
  have hd : Disjoint t.W J := by
    apply disjoint_left.mpr
    intro x hx hj
    have hm := hv x hx x (mem_union_left _ hj)
    rw [sub_self, norm_zero] at hm
    exact (not_le.mpr (mul_pos hl (Nat.cast_pos.mpr hr))) hm

  have hw : t.W ⊆ move c (box (4*r)) :=
    t.inner.trans (g.middle_band.trans ((Bridge.band_cover g).trans
      (map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
        (by omega)))))
  obtain ⟨s⟩ := h.at_scale hc hr hn hl hu hs ht hw hv
  have ha := zero_le_one.trans d.constant
  exact ⟨hd, s.budget hν, s.event hν (by positivity) hd.symm⟩

def raise (d : Rate) (z : ℝ) : Rate :=
  { d with H := max d.H z
           large := d.large.trans (le_max_left _ _)
           decay := d.decay.trans (Real.rpow_le_rpow (by linarith [d.two])
             (le_max_left _ _) d.pos.le) }

def Plans (hν : IsFreeBoundaryState betaChi ν) (p q : ℕ) (K : ℝ) (d : Rate)
    (c : Site) (r : ℕ) (J : Finset Site) : Prop :=
  ∀ (g : Gap c r J) (j : ℕ), Ready d r g.width (ratio r j) →
    ratio r j ^ (4*d.p) ≤ r → ∃ (Ω : Type) (_ : MeasurableSpace Ω),
      Nonempty (Design hν p q K g d (ratio r j) Ω)

theorem Cover.step (h : Cover ν C p) (a : Bridge.Calibration ν E F γ)
    (d : Rate) (q : ℕ) (hk : 0 ≤ K) (hc : C ≤ d.C) :
    ∃ z : ℝ, ∀ (c : Site) (r : ℕ) (J : Finset Site),
      Plans a.free p q K d c r J → Step (raise d z) (White.table a.free (boxSum ν r)) c r J := by

  obtain ⟨z, hz⟩ := eventually_atTop.1 (Bridge.trial_mean a d q hk)
  refine ⟨z, ?_⟩
  intro c r J hp g j hn hr L R hl hu
  have he : Ready d r g.width (ratio r j) :=
    ⟨(le_max_left _ _).trans hn.large, hn.radius, hn.width⟩
  obtain ⟨Ω, inst, ⟨t⟩⟩ := hp g j he hr
  obtain ⟨hd,hb,ht⟩ := t.budget h hc he
  obtain ⟨hi,hg⟩ := t.substitute ht
  have hj := Bridge.cross_integrable a.free g t.ρ t.Y t.A t.inner
    (fun x => (t.support x).1) t.chosen hl.1 hu.1 t.weight t.mask t.plan
  have hm := hz (ratio r j) ((le_max_right d.H z).trans hn.large) g he hl hu
    t.ρ t.Y t.A t.inner t.support t.chosen t.count t.avoidance hj
  exact ⟨Ω, inst, ⟨⟨t.ρ,t.W,t.Y,t.A,t.inner,hd,t.support,t.chosen,hb,hi,hj,hg,hm⟩⟩⟩

theorem Cover.steps (h : Cover ν C p) (a : Bridge.Calibration ν E F γ) {m : ℕ}
    (hp : ∃ (d : Rate) (q : ℕ) (K : ℝ), 0 ≤ K ∧ C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
        Plans a.free p q K d c r (B.biUnion Layer.rect)) :
    ∃ d : Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
      Step d (White.table a.free (susceptibility ν r)) c r (B.biUnion Layer.rect) := by

  obtain ⟨d,q,K,hk,hc,hs⟩ := hp
  obtain ⟨z,hz⟩ := h.step a d q hk hc
  refine ⟨raise d z, ?_⟩
  filter_upwards [hs] with r hr
  exact fun c B hb => hz c r _ (hr c B hb)

theorem Cover.ramp (h : Cover ν C p) (a : Bridge.Calibration ν E F γ)
    (hp : ∀ m : ℕ, ∃ (d : Rate) (q : ℕ) (K : ℝ), 0 ≤ K ∧ C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
        Plans a.free p q K d c r (B.biUnion Layer.rect)) :
    Layer.Ramp ν :=
  White.ramp a.free fun m => h.steps a (hp m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
