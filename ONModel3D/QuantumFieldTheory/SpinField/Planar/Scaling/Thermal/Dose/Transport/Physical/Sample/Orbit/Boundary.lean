module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Extension
import Mathlib.Tactic.Linarith

/-! At any sufficiently large fixed separation the original pair
and the pair at the dilated separation have identical endpoint
vectors in the two gauges. -/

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

def first (Q : ι → Pair) : ι → Wall.Observable := fun i => (Q i).X
def second (Q : ι → Pair) : ι → Wall.Observable := fun i => (Q i).Y

include hn hk hi in
theorem boundary :
    ∀ᶠ y in (atTop : Filter ℝ), ∀ t, 0 < t → 16*t < y →
      Endpoints A₀ N₁ t (first ((Q₀) y)) (second ((Q₀) y))
        (ξ (4*t)) (y^(2*d₀) • ξ (y-16*t)) := by
  filter_upwards [eventually_curry_iff.mp Z.inner,eventually_curry_iff.mp Z.outer] with y hx hy
  intro t ht hty
  exact ⟨near_forecast (W := fun z => (Z.Q (y,z)).X) hk hi hn (by positivity : 0 < 4*t)
      hx (fun z => (Z.Q (y,z)).near_nonneg),
    far_forecast (W := fun z => (Z.Q (y,z)).Y) hk hi hn (by positivity : 0 < 16*t)
      hty hy (fun z => (Z.Q (y,z)).far_nonneg)⟩

def normalized (r d : ℝ) (X : ι → Wall.Observable) : ι → Wall.Observable := fun i => r^d • X i

include hn hk hi in
theorem boundary_scaled (r : Spacing) :
    ∀ᶠ y in (atTop : Filter ℝ),
      Endpoints (Thermal.Exclusion.Detection.Mixing.pull (frame A G r.val) pj) N₁ r.val
        (normalized r.val d₀ (first ((Q₀) (r.val*y))))
        (normalized r.val (-d₀) (second ((Q₀) (r.val*y))))
        (ξ (4*1)) (y^(2*d₀) • ξ (y-16*1)) := by
  have hr := r.property
  filter_upwards [(tendsto_id.const_mul_atTop hr).eventually (boundary Z hn hk hi),
    eventually_gt_atTop (40:ℝ)] with y h₁ hy
  have he := h₁ _ hr (by dsimp; rw [mul_comm 16]; exact mul_lt_mul_of_pos_left (by linarith) hr)
  change Endpoints _ _ _ (first ((Q₀) (r.val*y))) (second ((Q₀) (r.val*y)))
    (ξ (4*r.val)) ((r.val*y)^(2*d₀) • ξ (r.val*y-16*r.val)) at he
  have hl := he.left
  have hu := he.right
  rw [congrArg (ξ) (show 4*r.val = r.val*(4*1) by ring)] at hl
  rw [show r.val*y-16*r.val = r.val*(y-16*1) by ring] at hu
  rw [frame_pull A G pj hr]
  exact ⟨hl.dilated hr (by norm_num),hu.dilated hr (by linarith) (by linarith)⟩

theorem view_normalized (Q : ι → Pair) (g f : Annulus t) (s w d : ℝ) (r : Spacing) (i : ι) :
    view h j (normalized r.val d (first Q)) (normalized r.val (-d) (second Q)) g f s w i =
      view h j (first Q) (second Q) g f s w i :=
  integral_congr_ae (.of_forall fun σ => congrArg
    (fun z : ℝ => (z:ℂ) * moved (u (j i)) (signal h g (j i)) (signal h f (j i)) s w σ)
    (cancel_weight r.property d _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
