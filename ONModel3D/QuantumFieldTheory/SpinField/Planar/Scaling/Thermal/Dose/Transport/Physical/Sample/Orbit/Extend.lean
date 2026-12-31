module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Trial
import Mathlib.Tactic.Linarith

/-! For any fixed scale, all sufficiently distant pairs satisfy
the same comparison for every opening of the transverse strip.
Only the removal of that strip remains before taking the outer limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}
open Critical QFTInfra.Foundation
open Uniqueness (Realizes)
open Wall.Separation (Annulus Window)
open Stiffness.Markov (lower upper)
open Along (Phase Cost flight)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {D : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {M : FieldLaw 2} (h : Realizes ν D p u M)
    (hD : IsRawField D) {t δ : ℝ} {g f : Annulus t} {j : ι → ℕ}

open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le complex_zero)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Disk (project0 origin)
open Thermal.Exclusion.Detection.Positive.Disk.Slit
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame step)
open Thermal.Exclusion.Delete.Exterior (Motion System)
open Thermal.Exclusion.Detection.Mixing (RegularHeat)

variable {s w : ℝ} {U : Ultrafilter ℕ}

variable [CompleteSpace P.E] {A : Frame P (U : Filter ℕ)} {G : Motion P}
    {a b Δ : ℝ} {J : ℕ} {r : Spacing} {o : P.E} {T R : P.E →L[ℝ] P.E}
    {V : Set (P.E →L[ℝ] P.E)} {g₁ f₁ : Annulus 1}

local notation "out" => Annulus.outward r Δ
local notation "r₀" => r.val
local notation "B₀" => frame A G r₀
local notation "L₀" => frame A G a
local notation "L₁" => frame A G (r₀*a)

open Detection.Positive.Cross.Turn (Fixed)
open Detection.Positive.Cross (Requirement)
open Detection.Positive.Cross.Signed (Realization)
open Thermal.Exclusion.Delete.Exterior (PointField)
open Thermal.Exclusion.Detection.Mixing (averaged)

variable {C₀ : ℝ → Frame P (U : Filter ℕ)} {R₀ : Requirement P (U : Filter ℕ) u}
    (Z : Realization C₀ χ ψ R₀)
    (hu : (U : Filter ℕ) ≤ atTop) (hn : Tendsto u (U : Filter ℕ) atTop)
    (hk : PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) Z.K)
    (hi : ∀ t, 0 < t → Fixed A (G.orbit (P.bottom χ) (P.ground χ) t))

local notation "ξ" => G.orbit (P.bottom χ) (P.ground χ)
local notation "d₀" => P.bottom χ
local notation "λ₁" => Filter.curry (atTop : Filter ℕ) (U : Filter ℕ)
local notation "pj" => (tendsto_snd.mono_left curry_le_prod : Tendsto Prod.snd λ₁ (U : Filter ℕ))
local notation "A₀" => Thermal.Exclusion.Detection.Mixing.pull A pj
local notation "A₁" => Thermal.Exclusion.Detection.Mixing.pull B₀ pj
local notation "N₁" => u ∘ (Prod.snd : ℕ × ℕ → ℕ)
local notation "Q₀" => fun y z => averaged (Z.Q (y,z))

variable (hs : System A G u J b) (hh : RegularHeat P)
    (hm : Magnetic h hD A G Δ) (hv : Supply A G u o V)
    {X Y : ℕ × ℕ → Pair} {x z : P.E}

local notation "X₀" => first X
local notation "Y₀" => second X
local notation "X₁" => first Y
local notation "Y₁" => second Y
local notation "pj₀" => (Prod.snd : ℕ × ℕ → ℕ)

def Matches (l : Filter ι) (j : ι → ℕ) (Q R : ι → Pair) (r : Spacing) (Δ : ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ g f : Annulus 1, Halves δ g f →
    Tendsto (fun i => paired h j R (Annulus.outward r Δ g) (Annulus.outward r Δ f) i -
      paired h j Q g f i) l (𝓝 0)

include hu hk hi hs hh hm hv

theorem matching (hd : 0 ≤ d₀) (he : P.bottom ψ = d₀) (r : Spacing) :
    ∀ᶠ y in (atTop : Filter ℝ),
      Priced λ₁ N₁ y ((Q₀) y) ∧ Priced λ₁ N₁ (r.val*y) ((Q₀) (r.val*y)) ∧
      Matches h λ₁ pj₀ ((Q₀) y) ((Q₀) (r.val*y)) r Δ := by
  have hn := h.strict.tendsto_atTop.mono_left hu
  have hp := priced Z hn hd he
  filter_upwards [hp,(tendsto_id.const_mul_atTop r.property).eventually hp,
    boundary Z hn hk hi,boundary_scaled Z hn hk hi r,eventually_gt_atTop (40:ℝ)]
    with y h₁ h₂ h₃ h₄ hy
  refine ⟨h₁,h₂,fun δ hδ g f hf => ?_⟩
  exact trial h hD hu hs hh hm hv hδ hy hf h₁ h₂ (h₃ 1 one_pos (by linarith)) h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
