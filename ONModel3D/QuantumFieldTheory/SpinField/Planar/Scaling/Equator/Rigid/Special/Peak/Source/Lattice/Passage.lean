module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Exhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass to a tested trajectory using only convergence at separated
sites and an outer tail bound on the lattice. The continuum tail
already follows from the spherical representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (Kernel Representation trajectory)

def Tails (u : Ultrafilter ℕ) (F : ℕ → Frame) (w : ℕ → Window)
    (a τ σ : ℕ → ℝ) (ε n h : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ R in atTop, ∀ᶠ i in u,
    dist (sample (F i) (w i) (a i) (τ i) (σ i) ε n h)
      (boxIntegral R (body (F i) (w i) (a i) (τ i) (σ i) ε n h)) < δ

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d : ℝ} {K : Kernel} {m : Point 2 → ℝ} {C : ℝ}

theorem Tails.limit (hb : Tails u F w a τ σ ε n h) (he : Separated u P F w a τ σ t s h)
    (hF : Prepared u F w) (hu : (u : Filter ℕ) ≤ atTop)
    (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s)
    (H : WindowBound n) (hh : 0 < h) (hh' : h < H.δ) (hd : d ≠ 0)
    (r : Representation (unitField P d) d (s ^ (-(d/2))) ε C K m)
    (hc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x v) (multiplier t s x v)) :
    Tendsto (fun i => sample (F i) (w i) (a i) (τ i) (σ i) ε n h) u
      (𝓝 (trajectory P t s ε n h)) := by
  obtain ⟨B⟩ := Diagonal.probe_bound H hh hh'.le
  have hl := continuum_limit hd hp hh r B hc
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hp' : 0 < δ / 3 := by linarith
  obtain ⟨R, hR, hR'⟩ := ((hb _ hp').and (Metric.tendsto_nhds.mp hl _ hp')).exists
  have hL := he.local_limit hF hu ht hs hp r.positive H hh hh'
    (isCompact_closedBall 0 R) (isCompact_closedBall 0 R)
  filter_upwards [hR, Metric.tendsto_nhds.mp hL _ hp'] with i hi hi'
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add hi
    ((dist_triangle _ _ _).trans_lt (add_lt_add hi' hR')))).trans_eq (by ring)

theorem tested (hF : Prepared u F w) (hu : (u : Filter ℕ) ≤ atTop) (hd : d ≠ 0)
    (hr : ∀ s > 0, ∀ ε > 0, ∃ (K : Kernel) (m : Point 2 → ℝ) (C : ℝ),
      Representation (unitField P d) d (s ^ (-(d/2))) ε C K m)
    (hc : ∀ z ∈ domain, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      Carries P (mapped z.1 z.2 x v) (multiplier z.1 z.2 x v))
    (he : ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), Separated u P F w a (Prod.fst ∘ y) (Prod.snd ∘ y) z.1 z.2 h)
    (hb : ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) →
      ∀ ε > 0, ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        Tails u F w a (Prod.fst ∘ y) (Prod.snd ∘ y) ε n h) :
    Tested u P F w a := by
  intro z hz y hy ε hε n
  obtain ⟨K, m, C, r⟩ := hr z.2 hz.2 _ hε
  obtain ⟨H⟩ := window_bound n
  have hy' := (tendsto_nhdsWithin_iff.mp hy).1
  filter_upwards [he z hz y hy, hb z hz y hy ε hε n, Ioo_mem_nhdsGT H.gap] with h hl hq hh
  exact hq.limit hl hF hu hy'.fst_nhds hy'.snd_nhds hz.2 H hh.1 hh.2 hd r (hc z hz)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
