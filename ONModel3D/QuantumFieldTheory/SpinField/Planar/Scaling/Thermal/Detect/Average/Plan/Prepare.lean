module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The same finite sample works in every volume containing the
specified enlarged box, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {R : ℕ} {N η : ℝ} (t : Grid β ν R N)
    {D J Λ : Finset Site} {c : Site} {m K : ℕ} (g : Gap c R D)

theorem chosen (hw : 1 / g.width ≤ N^t.β) (ω : t.Ω (t.U g J)) :
    t.A (t.U g J) ω ⊆ t.W g J :=
  Geometry.subset t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
    t.size.block_fits _ ω

theorem distance (x : Site) (hx : x ∈ t.W g J) (y : Site) (hy : y ∈ J ∪ g.P) :
    3 * (N^(-(4*t.β)) * R) ≤ ‖x-y‖ :=
  t.size.clearance.2.2.2.trans (Geometry.region_distance hx hy)

theorem count (T : Finset (Site × Site)) (ht : T.card ≤ m) (hl : (m:ℝ)+343 ≤ N)
    (he : J = T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) (ω : t.Ω (t.U g J)) :
    ∃ S : Finset (Site × Site),
      J ∪ t.A (t.U g J) ω = S.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∧ (S.card : ℝ) ≤ N^4 := by
  subst J
  exact Geometry.count t.size.positive t.size.side_pos t.size.block_le t.ratio.le
    hl (Geometry.core_cover g _ _) T ht _ ω

variable [Coupling β] in
theorem avoid {P : Finset Site} (G : Gap c R P)
    (hv : move c (box (2*R)) ⊆ Λ)
    (he : Real.exp (-(N^(epsilon t.α-2*η) / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Geometry.Crosses β ν G J (t.V (t.U g J)) Λ t.r
      (Bridge.Mesh.threshold ν t.r N η) (1/N^K)) :
    Bridge.Mean β ν (t.law (t.U g J)) G.left.band G.right.band
      (fun ω => J ∪ t.A (t.U g J) ω) Λ R (2/N^K) := by
  refine (Geometry.Size.avoid t.size) t.resolution.growth.free G Geometry.allowed_subset hv ?_ he hc
  rw [δ,d,Bridge.Mesh.threshold,show ∀ u v w : ℝ, 3-(u+v)+(v-2*w) = 3-u-2*w by
    intro u v w; ring]
  exact le_of_eq (by ring)

end

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics MeasureTheory Shell
open NonGaussian (boxSum)
open scoped ENNReal

variable {ν : Scale.State} {n B : ℕ} {M δ m N : ℝ} (g : Problem n M δ m B)
    (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ)

def finiteTail (C α : ℝ) : Prop :=
  ∀ e : Set White.Sample,
    (∫ q in e, max (Centered.increment β (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W g.J G.P (t.W G g.J)
      (g.panel k u) q) 0 ∂White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)) ≤
      (4 * (C * N^α) + 15) * Real.sqrt ((White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)).real e)

def finiteEstimate (C α : ℝ) : Prop :=
  t.finiteTail g G k u C α →
    t.average (t.U G g.J) (t.W G g.J) (Auxiliary.gain (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G) ≤
      ENNReal.ofReal (C / (N^α)^2 *
        (1 + Auxiliary.price (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G (t.W G g.J)) / 2)

theorem auxiliary {d : Rate} (hb : 0 < B) (hn : 2 ≤ N)
    (hw : 1/G.width ≤ N^t.β)
    (hp : Auxiliary.price (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G (t.W G g.J) ≤ d.C * N^d.α)
    (he : t.finiteTail g G k u d.C d.α) (hs : t.finiteEstimate g G k u d.C d.α) :
    ∃ p : Auxiliary.Plan (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G d N (t.Ω (t.U G g.J)),
      p.ρ = t.law (t.U G g.J) ∧ p.A = t.A (t.U G g.J) := by
  let F := Auxiliary.gain (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G
  let z := d.C / (N^d.α)^2 *
    (1 + Auxiliary.price (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G (t.W G g.J))
  have hm := Shell.submodular ((Shell.Problem.resamples (β := β) g) hb) (NonGaussian.boxSum ν B)
  have hz : 0 < z := by
    have h : 0 ≤ Auxiliary.price (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G (t.W G g.J) :=
      hm.cmi_nonneg_of_disjoint (truth_disjoint (G.middle_inner.mono_right Geometry.region_middle))
    have := d.constant
    unfold z
    positivity
  obtain ⟨Y,hY,hy⟩ := t.select d.degree hn F (fun _ ω =>
    hm.cmi_nonneg_of_disjoint (truth_disjoint (G.middle_inner.mono_right
      ((t.chosen G hw ω).trans Geometry.region_middle)))) hz (hs he)
  exact ⟨⟨_,_,fun _ => Y,_,Geometry.region_middle,fun _ => hY,t.chosen G hw,
    hp,Integrable.of_finite,hy⟩,rfl,rfl⟩

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ} {T : ℕ}

open Filter StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)


variable {ν : State} {α : ℝ} {J : ℕ}

theorem passage (ht : Current.BoundedTwist)
    (a : Reserve α J) (K m : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β],
      ∀ {R i : ℕ} {D P Λ : Finset Site} {c : Site}
      (t : Grid β ν R N) (g : Gap c R D) (G : Gap c R P) (T : Finset (Site × Site)),
      (R:ℝ) * Thermal.m β ≤ 1 → t.α = α → t.β = a.β → t.J = J → t.r = 2^i →
      T.card ≤ m → 1/g.width ≤ N^a.γ → G.low ≤ g.low → g.high ≤ G.high →
      move c (box (2*R)) ⊆ Λ →
      Bridge.Mean β ν (t.law (t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect))) G.left.band G.right.band
        (fun ω => T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∪ t.A (t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect)) ω) Λ R (2/N^K) := by
  filter_upwards [Geometry.exponential a.cost K,
    Bridge.Mesh.crosses ht a.time a.distance (by linarith only [a.small])
      a.boundary a.width a.transit K m] with N he hc
  intro β ν _ R i D P Λ c t g G T hmass hα hβ hj hr hm hw hl hu hv
  refine t.avoid g G hv (η := a.η) (by rwa [hα]) ?_
  have hn : (R:ℝ)/2^i = N := by simpa only [hr,Nat.cast_pow,Nat.cast_two] using t.ratio
  have hs := t.loss (Geometry.core_cover g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) t.w)
  change ((t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) \ t.V (t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect))).card : ℝ) ≤
    R^3 * N^(-(t.σ/2)) at hs
  rw [Grid.σ,hα,hj] at hs
  rw [hr]
  refine hc β ν t.resolution.growth.free g G T hmass hm hn hw hl hu ?_ ?_ hv
  · rw [← hβ]
    exact Geometry.allowed_subset
  · rw [← hβ]
    exact hs

end

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {α C : ℝ} {J : ℕ} {d : Rate}

structure Grid.Matches {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    (a : Reserve α J) (C : ℝ) (i : ℕ) : Prop where
  growth : t.α = α
  constant : t.C = C
  clearance : t.β = a.β
  steps : t.J = J
  radius : t.r = 2^i

theorem prepare (ht : Current.BoundedTwist) (ha : 0 < α) (C : ℝ) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (K m : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β],
      ∀ {R i : ℕ} {D P : Finset Site} {c : Site}
      (g : Gap c R D) (G : Gap c R P) (T : Finset (Site × Site)),
      Scale.Growth β ν α C R → (R:ℝ) * Thermal.m β ≤ 1 →
      T.card ≤ m → (R:ℝ)/2^i = N → 1/g.width ≤ N^a.γ → G.low ≤ g.low → g.high ≤ G.high →
      ∃ t : Grid β ν R N, t.Matches a C i ∧ 1/g.width ≤ N^t.β ∧
        ∀ Λ : Finset Site, move c (box (4*R)) ⊆ Λ →
          Bridge.Mean β ν (t.law (t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect))) G.left.band G.right.band
            (fun ω => T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect ∪ t.A (t.U g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect)) ω) Λ R (2/N^K) := by
  filter_upwards [passage ht a K m, grids ha a.pos a.tiny hh hf C] with N hc he
  intro β ν _ R i D P c g G T h hmass hm hr hw hl hu
  obtain ⟨t,hα,hC,hβ,hj,hi⟩ := he β ν R (2^i) h (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hr)
  refine ⟨t,⟨hα,hC,hβ,hj,hi⟩,hw.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
    (a.order.trans_eq hβ.symm)),fun Λ hΛ => ?_⟩
  have hv : move c (box (2*R)) ⊆ Λ :=
    Subset.trans (map_subset_map.mpr
      ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))) hΛ
  exact hc β ν t g G T hmass hα hβ hj hi hm hw hl hu hv

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
