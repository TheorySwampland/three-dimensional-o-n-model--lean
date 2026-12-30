module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Labels
import Mathlib.Tactic.Linarith

/-! Calibrated sources compare against any displaced annular halves.
For early displacements their magnetic reading precedes both sources.
Separate analytic continuation then gives the desired comparison
throughout the positive slab. -/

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
open Thermal.Exclusion.Detection.Mixing (RegularHeat pull)

variable {s w : ℝ} {U : Ultrafilter ℕ}

variable [CompleteSpace P.E] {A : Frame P (U : Filter ℕ)} {G : Motion P}
    {a b Δ : ℝ} {J : ℕ} {r : Spacing} {o : P.E} {T R : P.E →L[ℝ] P.E}
    {V : Set (P.E →L[ℝ] P.E)} {g₁ f₁ : Annulus 1}

local notation "out" => Annulus.outward r Δ
local notation "r₀" => r.val
local notation "B₀" => frame A G r₀
local notation "L₀" => frame A G a
local notation "L₁" => frame A G (r₀*a)

def Magnetic (A : Frame P (U : Filter ℕ)) (G : Motion P) (Δ : ℝ) : Prop :=
  ∀ (r : Spacing) (g f : Annulus 1) (e : Bool) (s w : ℝ), s < -9 → w < -9 →
    ∃ x, Thermal.Exclusion.Detection.Positive.Disk.Cone.Realizes A (fun i => project0 (screen h hD g f s w e i)) x ∧
      Thermal.Exclusion.Detection.Positive.Disk.Cone.Realizes A (fun i => project0
        (screen h hD (Annulus.outward r Δ g) (Annulus.outward r Δ f) (r.val*s) (r.val*w) e i))
        (G.L r.val x)

structure Supply (A : Frame P (U : Filter ℕ)) (G : Motion P) (u : ℕ → ℕ)
    (o : P.E) (V : Set (P.E →L[ℝ] P.E)) : Prop where
  total : Total o V
  vacuum : ∀ a > (0:ℝ), Thermal.Exclusion.Detection.Positive.Disk.Cone.Realizes (frame A G a) (fun _ => origin) o
  available : ∀ a > (0:ℝ), ∀ T ∈ V, Nonempty (Lift (frame A G a) u a T)

variable (hu : (U : Filter ℕ) ≤ atTop) (hs : System A G u J b)
    (hh : RegularHeat P) (hm : Magnetic h hD A G Δ) (hv : Supply A G u o V)
    (ha : 0 < a) (hd : 0 < δ) (had : 384*a ≤ δ) (hay : 192*a ≤ y) (hy : 0 < y)
    (hf : Halves δ g₁ f₁)

include hu hs hh hm hv ha hd had hay hy hf

theorem chamber (L : Lift L₀ u a T) (K : Lift L₀ u a R)
    (L' : Lift L₁ u (r₀*a) T) (K' : Lift L₁ u (r₀*a) R) (s w : ℝ) :
    Tendsto (fun i => view h id L'.early (K'.late (r₀*y)) (out g₁) (out f₁) (r₀*s) (r₀*w) i -
      view h id L.early (K.late y) g₁ f₁ s w i) (U : Filter ℕ) (𝓝 0) := by
  have hr := r.property
  have hn := h.strict.tendsto_atTop.mono_left hu
  have hz := L.between K hn ha had hay
  have hz' := L'.between K' hn (mul_pos hr ha)
    (δ := r₀*δ) (s := r₀*y)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left had hr.le)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hay hr.le)
  refine compare hn hd hr hz hz' (halves h hD hd hf id)
    (halves h hD (mul_pos hr hd) (hf.scaled r Δ) id) (c := -10) (b := -10) ?_ s w
  have hm' : ∀ᶠ z : ℝ in 𝓝 (-10), z < -9 := gt_mem_nhds (by norm_num)
  filter_upwards [hm'] with q hq
  filter_upwards [hm'] with v hv'
  refine parts h hD (j := id) (g := g₁) (f := f₁) (g' := out g₁) (f' := out f₁)
    (q := L.early) (v := K.late y) (z := L'.early) (x := K'.late (r₀*y))
    (s := q) (w := v) (s' := r₀*q) (w' := r₀*v) fun e => ?_
  obtain ⟨x,hx,hx'⟩ := hm r g₁ f₁ e q v hq hv'
  have h₁ := screen_earlier h hD g₁ f₁ e (s := q) (w := v) one_pos (by simpa using hq) (by simpa using hv')
  have h₂ := screen_earlier h hD (out g₁) (out f₁) e hr
    (s := r₀*q) (w := r₀*v)
    (by simpa only [mul_neg,mul_comm r₀ 9] using mul_lt_mul_of_pos_left hq hr)
    (by simpa only [mul_neg,mul_comm r₀ 9] using mul_lt_mul_of_pos_left hv' hr)
  exact L.compare K hs hn hh ha (hv.vacuum _ ha) L' K' hr (hv.vacuum _ (mul_pos hr ha))
    hy (h₁.filter_mono hu) (h₂.filter_mono hu) hx hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
