module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Rate
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The same finite sample works in every volume containing the
specified enlarged box. The ratio threshold is chosen before fixing a
gap, a pin configuration, or the volume of a finite exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter Finset StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Bridge.Mesh (Transit)

variable {ν : State} {α C : ℝ} {J : ℕ} {d : Rate}

/-- The unpinned ordinary transit bound, uniform in all volumes. -/
def Reserve.transits (a : Reserve α J) (ν : State) (K : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R i : ℕ} {D Λ : Finset Site} (g : Gap c R D),
    (R:ℝ)/2^i = N → 1/g.width ≤ N^a.γ → move c (box (4*R)) ⊆ Λ →
      Transit ν g Λ N a.η K

structure Grid.Matches {R : ℕ} {N : ℝ} (t : Grid ν R N)
    (a : Reserve α J) (C : ℝ) (i : ℕ) : Prop where
  growth : t.α = α
  constant : t.C = C
  clearance : t.β = a.β
  steps : t.J = J
  radius : t.r = 2^i

theorem prepare (ht : Current.BoundedTwist) (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (K m : ℕ) (htr : a.transits ν K) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D P : Finset Site} {c : Site}
      (g : Gap c R D) (G : Gap c R P) (T : Finset (Site × Site)),
      T.card ≤ m → (R:ℝ)/2^i = N → 1/g.width ≤ N^a.γ → G.low ≤ g.low → g.high ≤ G.high →
      ∃ t : Grid ν R N, t.Matches a C i ∧ 1/g.width ≤ N^t.β ∧
        ∀ Λ : Finset Site, move c (box (4*R)) ⊆ Λ →
          Bridge.Mean ν (t.law (t.U g (T.biUnion rect))) G.left.band G.right.band
            (fun ω => T.biUnion rect ∪ t.A (t.U g (T.biUnion rect)) ω) Λ R (2/N^K) := by
  filter_upwards [passage h.free ht a K m, htr, grids h a.pos a.tiny hh hf] with N hc hs he
  intro R i D P c g G T hm hr hw hl hu
  obtain ⟨t,hα,hC,hβ,hj,hi⟩ := he R (2^i) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hr)
  refine ⟨t,⟨hα,hC,hβ,hj,hi⟩,hw.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
    (a.order.trans_eq hβ.symm)),fun Λ hΛ => ?_⟩
  have hv : move c (box (2*R)) ⊆ Λ :=
    Subset.trans (map_subset_map.mpr
      ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))) hΛ
  exact hc t g G T hα hβ hj hi hm hw hl hu hv (hs g hr hw hΛ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
