module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Boundary
import Mathlib.Tactic.Linarith

/-! Return to the original observation points after passing through
the ordered chamber. The two supports move independently while
remaining on opposite sides of the same transverse strip. -/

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

theorem Between.mono {l' : Filter ι} {Z : ι → Ω → ℝ}
    (h : Between l N δ Z) (hl : l' ≤ l) : Between l' N δ Z := by
  obtain ⟨B,hb,h⟩ := h
  exact ⟨B,hb,h.filter_mono hl⟩

def paired (j : ι → ℕ) (Q : ι → Pair) (g f : Annulus t) (i : ι) :=
  ∫ σ, ((Q i).source σ:ℂ) * (signal h g (j i) σ * signal h f (j i) σ) ∂vacuum

theorem zero_view (j : ι → ℕ) (Q : ι → Pair) (g f : Annulus t) (i : ι) :
    view h j (first Q) (second Q) g f 0 0 i = paired h j Q g f i := by
  simp only [view,read,moved,offset_zero,Function.comp_apply,Along.flight_zero]
  rfl

include hu hs hh hm hv in
theorem trial (hd : 0 < δ) (hy : 40 < y) (hf : Halves δ g₁ f₁)
    (hx : Priced λ₁ N₁ y X) (hz : Priced λ₁ N₁ (r₀*y) Y)
    (h₀ : Endpoints A₀ N₁ 1 X₀ Y₀ x z)
    (h₁ : Endpoints A₁ N₁ r₀ (normalized r₀ d X₁) (normalized r₀ (-d) Y₁) x z) :
    Tendsto (fun i => paired h pj₀ Y (out g₁) (out f₁) i -
      paired h pj₀ X g₁ f₁ i) λ₁ (𝓝 0) := by
  have hr := r.property
  have hn : Tendsto N₁ λ₁ atTop := h.strict.tendsto_atTop.comp ((pj).mono_right hu)
  have hy' : 0 < y := by linarith
  have hb := hx.between hn hy' hd
  have hb' := hz.between hn (mul_pos hr hy') (mul_pos hr hd)
  have he (q v : ℝ) (hq : q ∈ Set.Ioo (9:ℝ) 11) (hw : v ∈ Set.Ioo (9:ℝ) 11) :
      Tendsto (fun i => view h pj₀ X₁ Y₁ (out g₁) (out f₁) (r₀*q) (r₀*v) i -
        view h pj₀ X₀ Y₀ g₁ f₁ q v i) λ₁ (𝓝 0) := by
    have ht := through h hD hu hs hh hm hv hd hy hf pj h₀ h₁ hq hw
    exact ht.congr fun i => congrArg (· - view h pj₀ X₀ Y₀ g₁ f₁ q v i)
      (view_normalized h Y _ _ _ _ _ _ _)
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun W hW => ?_
  have hc : ∀ᶠ q : ℝ in 𝓝 10, q ∈ Set.Ioo (9:ℝ) 11 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hv := compare (hn.mono_left hW) hd hr (hb.mono hW) (hb'.mono hW)
    (halves h hD hd hf pj₀) (halves h hD (mul_pos hr hd) (hf.scaled r Δ) pj₀)
    (c := 10) (b := 10) (hc.mono fun q hq => hc.mono fun v hv =>
      (he q v hq hv).mono_left hW) 0 0
  rw [mul_zero] at hv
  refine hv.congr fun i => ?_
  rw [← zero_view,← zero_view]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
