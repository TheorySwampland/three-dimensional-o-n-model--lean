module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Join
import Mathlib.Tactic.Linarith

/-! Stable annular characteristic functions on an arbitrary grid.
The comparison of the two charged observations is made at a fixed
exterior point before taking the outer limit. -/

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

open Thermal.Exclusion.Delete.Exterior (limits)
open Thermal.Exclusion.Wall.Separation.Distance (Uniform)
open Thermal.Dose.Uniform (phase Stable)
open NonGaussian (betaChi)

local notation "Z₀" => (fun z => averaged (Z.Q z))
local notation "η" => (fun z : ℝ × ℕ × ℕ => Prod.snd (Prod.snd z))
local notation "λ₂" => limits (U : Filter ℕ) (atTop : Filter ℕ)

include hu hk hi hs hh hm hv in
theorem stable (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hd : 0 ≤ d₀) (he : P.bottom ψ = d₀) (hQ : Uniform (U : Filter ℕ) atTop u Z₀) :
    Stable h η Z₀ λ₂ Δ := by
  intro r g
  have hr := r.property
  have ht : Tendsto (fun y : ℝ => r.val * y) atTop atTop := tendsto_id.const_mul_atTop hr
  have hj : Tendsto pj₀ λ₁ atTop := (pj).mono_right hu
  have hN := h.strict.tendsto_atTop.comp hj
  have hmove := Seam.shift h hD hu hQ hr (Annulus.outward r Δ g) ht
  have heq : Tendsto (fun z : ℝ × ℕ × ℕ => Thermal.Dose.Uniform.phase h η Z₀ (Annulus.outward r Δ g).val
      (r.val * z.1,z.2) - Thermal.Dose.Uniform.phase h η Z₀ g.val z) λ₂ (𝓝 0) := by
    intro s hs'
    refine eventually_curry_iff.mpr ?_
    filter_upwards [matching h hD Z hu hk hi hs hh hm hv hd he r,
      eventually_gt_atTop (40:ℝ)] with y hy hy'
    have h₁ := Seam.regions hy.1 hN one_pos (by linarith)
    have h₂ := Seam.regions hy.2.1 hN hr
      (by rw [mul_comm 40]; exact mul_lt_mul_of_pos_left hy' hr)
    exact Seam.compare h hν hD hp hj hy.2.2 h₁ h₂ g hs'
  simpa only [id_eq,sub_add_sub_cancel,zero_add] using hmove.add heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
