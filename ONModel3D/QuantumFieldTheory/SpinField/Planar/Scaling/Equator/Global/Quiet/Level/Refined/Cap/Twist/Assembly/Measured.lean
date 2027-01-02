module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Choose

/-! Assemble the two principal limits, every projected terminal
increment, and every paid node into one measured table. The only
limit taken here is the physical grid refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Twist.Fence (hood enlarged)
open Twist.Price (Projected Actual)
open Loop.Time

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {G : Ground H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {U : Motion H} {V : ℕ → ℕ → Motion H}
    {u κ t a d e ε A C : ℝ} {k N m n j : ℕ}
    {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {δ i o R : Bool → ℝ}
    {F : ℕ → Book.Index k N → H → ℝ} {Y : ℕ → ℕ → Bool → H → ℝ}

local notation "M" => planeNet G.net
local notation "p₀" => Fan.radius u 1
local notation "q₀" => Fan.radius u 2
local notation "g₀" => Dome.Chart M k N p₀ q₀ u t (1/16) Fence.span i
local notation "r₀" => Fence.Prepared k N p₀ q₀ u t κ a m
local notation "h₀" => Union.Roots M κ p₀ q₀ u δ i o R
local notation "B₀" => hood k N q₀ u t
local notation "L" => Log.loss u 30

open UniqueCFT.Entropy.Sweep (PlanarRigid)
open Read.Dyadic (Regional)

variable [TopologicalSpace.SeparableSpace H]

theorem measured (source : Lower.Source G τ V₁) (hd : Cell.Dilates G)
    (net : Mesh.Input M G.vacuum) (hc : Corner.Circles G)
    (hg : Regional G) (ht : PlanarRigid G.vacuum M)
    (f : Reservoir.Charts M G.vacuum U K e) (q : Reading D G.vacuum J l p)
    (h : Fence.Bound M G.vacuum K ε C) (hu : u < ε) (hA : 2*C ≤ A)
    (g : g₀) (r : r₀) (roots : h₀)
    (u₀ : ∀ b, Cyclic (M (ball 0 (R b))) G.vacuum)
    (v₀ : ∀ b, Cyclic (M (ball 0 (R b))).commutant G.vacuum)
    (hr : Nest.Reduces q.disk.1 q.disk.2 K)
    (hs : Preserves K V k N) (hv : ∀ j, V N j G.vacuum = G.vacuum)
    (hi : ∀ j, conjugate (V N j) (M (enlarged k N q₀ u t j)) ≤ D)
    (hN : ∀ n ≤ N, ∀ j < count k n,
      Twist.Price.Bounded q (V n j) (Mesh.charge M G.vacuum k p₀ q₀ t n j) d
        (A * L * (Fan.relative N n)^((1:ℝ)/32))) :
    Table M K q V k N u d (A * L) κ i o R u₀ v₀ := by
  obtain ⟨F,Y,w⟩ := Union.sequence net roots g.toSetting r
  obtain ⟨B,hB,hb⟩ := Band.uniform net hc hg hd ht Fence.ratio_mem
  have he (j : ℕ) (hj : j < count k N) (b : Bool) :=
    Union.terminal source hd g r net f w hj b hB
      (hb _ _ r.base_pos _ (r.fit (j := j) (b := b)))
  refine collect net f roots.pair roots.room r.chosen r.aligned u₀ v₀ q (F := F) ?_ ?_
  · filter_upwards [Union.fine roots r] with n hn
    have h₁ := w n hn.1
    refine ⟨h₁.cancel source hd g r.toLayout roots net (r.budget hn.1) hn.2.1,
      leaf f q h r hu hr hs hv hi he hn.1 h₁ hA,fun n j => ?_⟩
    rw [h₁.node]
    exact hN _ (Nat.le_of_lt_succ n.isLt) _ j.isLt
  filter_upwards [Union.fine roots r] with n hn b
  exact (w n hn.1).main net f hc hg roots g (hn.2.2 b) (hn.2.1 b) (u₀ b) (v₀ b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
