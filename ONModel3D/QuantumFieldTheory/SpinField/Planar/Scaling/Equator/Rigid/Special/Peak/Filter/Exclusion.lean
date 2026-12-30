module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sole low-energy restriction on the polar input. A spectral
gap on one physical system makes the mirror exponent uniform on that grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

variable [CompleteSpace H] {Θ : Conjugation H}
local notation "T" => unitRadial J l p
local notation "N₀" => fun i => ⌊R i⌋₊

/-- The real invariant cubic polar labels have no component through degree two. -/
def Excludes (ν : Stress.Fixed.Construction.Mesh.Grid.Law) (C : Frame P (u : Filter ℕ))
    (R : ℕ → ℝ) (j : P.E → H) (J : Conjugation H) (l : Flow (Motion H))
    (p : ℝ → H →L[ℂ] H) (a : ℝ) : Prop :=
  ∀ V : ℕ → Fin 3 → Observable, (∀ᶠ n in u, Trial ν (R n) (V n)) →
    ∀ v : Fin 3 → H, (∀ i, Represents C (fun n => ⌊R n⌋₊) j J l p a (fun n => V n i) (v i)) →
    ∀ i, ∀ d ≤ 2, part (unitRadial J l p) d (v i) = 0

variable {V : ℕ → Fin 3 → Observable}

theorem trial_priced (hs : Tendsto R u atTop)
    (hv : ∀ᶠ n in u, Trial ν (R n) (V n)) (i : Fin 3) :
    Priced ↑u N₀ (fun n => V n i) 1 := by
  filter_upwards [hv,hs.eventually_ge_atTop 0] with n h hn
  exact ⟨(h.reading i).bounded,((h.reading i).mono (half_le_self hn)).support,
    (prediction_le_m _ _ _).trans_eq h.unit⟩

omit [CompleteSpace H] in
theorem Labels.triple (h : Labels C N₀ j J l p a A) (hs : Tendsto R u atTop)
    (hv : ∀ᶠ n in u, Trial ν (R n) (V n)) :
    ∃ v : Fin 3 → H, (∀ i, ‖v i‖ ≤ A) ∧
      ∀ i, Represents C N₀ j J l p a (fun n => V n i) (v i) := by
  choose v hn hh using fun i => h.vector 1 one_pos _ (trial_priced hs hv i)
  exact ⟨v,fun i => (hn i).trans_eq (mul_one A),hh⟩

theorem Labels.polar (h : Labels C N₀ j J l p a A) (hν : IsFreeBoundaryState betaChi ν)
    (hs : Tendsto R u atTop) (hl : Levels T) (he : Excludes ν C R j J l p a) :
    ∃ d > (2:ℝ), ∃ B > (0:ℝ), ∀ V : ℕ → Fin 3 → Observable,
      (∀ᶠ n in u, Trial ν (R n) (V n)) → ∀ i, Decay ν u R a d B (fun n => V n i) := by
  obtain ⟨d,hd,hg⟩ := hl.gap 2
  have hpos := h.positive
  have hA := h.price
  refine ⟨d,hd,a^d*A,by positivity,fun V hv i => ?_⟩
  obtain ⟨v,hv',hr⟩ := h.triple hs hv
  exact (hr i).decay hν hs h.heat hl h.radius
    ((trial_priced hs hv i).mono fun _ h => ⟨h.1,h.2.1⟩) hg (he V hv v hr i) (hv' i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
