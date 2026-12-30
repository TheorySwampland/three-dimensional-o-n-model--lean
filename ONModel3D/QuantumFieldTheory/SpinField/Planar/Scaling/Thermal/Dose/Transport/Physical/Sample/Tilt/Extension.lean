module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Chamber
import Mathlib.Tactic.Linarith

/-! Comparison on calibrated sources passes to every pair of
positive charges having the same endpoint vectors in the two gauges.
The charges may use additional indices along a finer filter. -/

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

set_option maxHeartbeats 720000 in
omit [CompleteSpace P.E] in
theorem left_comp {p : ℕ → ℤ} {X : ℕ → Wall.Observable} {x : P.E}
    (hx : Left A p X x) (hj : Tendsto j l (U : Filter ℕ)) :
    Left (Thermal.Exclusion.Detection.Mixing.pull A hj) (p ∘ j) (X ∘ j) x := by
  have hp := hj.eventually hx.positive
  have he := hj.eventually hx.early
  have hv := realizes_comp hj hx.limit
  exact ⟨hp,he,hv⟩

set_option maxHeartbeats 720000 in
omit [CompleteSpace P.E] in
theorem right_comp {p : ℕ → ℤ} {X : ℕ → Wall.Observable} {x : P.E}
    (hx : Right A p X x) (hj : Tendsto j l (U : Filter ℕ)) :
    Right (Thermal.Exclusion.Detection.Mixing.pull A hj) (p ∘ j) (X ∘ j) x := by
  have hp := hj.eventually hx.positive
  have he := hj.eventually hx.late
  have hv := realizes_comp hj hx.limit
  exact ⟨hp,he,hv⟩

variable (hu : (U : Filter ℕ) ≤ atTop) (hs : System A G u J b)
    (hh : RegularHeat P) (hm : Magnetic h hD A G Δ) (hv : Supply A G u o V)
    (hd : 0 < δ) (hy : 40 < y) (hf : Halves δ g₁ f₁)
    (hj : Tendsto j l (U : Filter ℕ))
    {X Y X' Y' : ι → Wall.Observable} {x z : P.E}

structure Endpoints (A : Frame P l) (N : ι → ℕ) (t : ℝ)
    (X Y : ι → Wall.Observable) (x z : P.E) : Prop where
  left : Left A (level N (4*t)) X x
  right : Right A (level N (16*t)) Y z

include hu hs hh hm hv hd hy hf hj

set_option maxHeartbeats 950000 in
theorem through
    (h₀ : Endpoints (Thermal.Exclusion.Detection.Mixing.pull A hj) (u ∘ j) 1 X Y x z)
    (h₁ : Endpoints (Thermal.Exclusion.Detection.Mixing.pull (frame A G r.val) hj)
      (u ∘ j) r.val X' Y' x z)
    (hq : s ∈ Set.Ioo (9:ℝ) 11) (hw : w ∈ Set.Ioo (9:ℝ) 11) :
    Tendsto (fun i => view h j X' Y' (out g₁) (out f₁) (r₀*s) (r₀*w) i -
      view h j X Y g₁ f₁ s w i) l (𝓝 0) := by
  have hr := r.property
  have hn := h.strict.tendsto_atTop.mono_left hu
  have ht := hj.mono_right hu
  have hy' : (16:ℝ)*1 < y := by linarith
  let a := min δ y / 384
  have ha : 0 < a := div_pos (lt_min hd (by linarith)) (by norm_num)
  have had : 384*a ≤ δ := by unfold a; linarith only [min_le_left δ y]
  have hay : 192*a ≤ y := by unfold a; linarith only [min_le_right δ y,hy]
  have hb := mul_pos hr ha
  have ho := hv.vacuum a ha
  have ho' := hv.vacuum (r₀*a) hb
  refine parts h hD (j := j) (q := X) (v := Y) (z := X') (x := Y') (g := g₁) (f := f₁)
    (g' := out g₁) (f' := out f₁) (s := s) (w := w) (s' := r₀*s) (w' := r₀*w) fun e => ?_
  refine Thermal.Exclusion.Detection.Positive.Disk.Slit.replace
    (screen_middle h hD g₁ f₁ e (s := s) (w := w) one_pos (by simpa using hq) (by simpa using hw) ht)
    (screen_middle h hD (out g₁) (out f₁) e hr (scaled_time hr hq) (scaled_time hr hw) ht)
    h₀.left h₁.left h₀.right h₁.right
    (hv.total.dense G ha (by norm_num : (0:ℝ) < 4*1) x)
    (hv.total.dense G ha (sub_pos.mpr hy') z) ?_
  rintro _ ⟨R,hR,rfl⟩
  obtain ⟨K⟩ := hv.available _ ha _ hR
  obtain ⟨K'⟩ := hv.available _ hb _ hR
  have h₁₆ : (0:ℝ) < 16*1 := by norm_num
  have hk := K'.right_scaled hs hn hh ha hr ho' h₁₆ hy'
  rw [show r₀*(16*1) = 16*r₀ by ring] at hk
  refine ⟨_,_,right_comp (K.right hs hn hh ha ho h₁₆ hy') hj,right_comp hk hj,?_⟩
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨L⟩ := hv.available _ ha _ hT
  obtain ⟨L'⟩ := hv.available _ hb _ hT
  have h₄ : (0:ℝ) < 4*1 := by norm_num
  have hl := L'.left_scaled hs hn hh ha hr ho' h₄
  rw [show r₀*(4*1) = 4*r₀ by ring] at hl
  refine ⟨_,_,left_comp (L.left hs hn hh ha ho h₄) hj,left_comp hl hj,?_⟩
  have hc := chamber h hD hu hs hh hm hv ha hd had hay (by linarith) hf L K L' K' s w
  have he := ((part e).continuous.tendsto _).comp (hc.comp hj)
  rw [map_zero] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,map_sub,part_view h hD,id_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
