module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Subtracting the same scalar contact at each point leaves a locally integrable magnetic insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open MeasureTheory
open Ward (nearby)
variable {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u) (hp : Prepared a V f t α)

include hu hp

theorem channel_regular {T : ℝ} (L : Spectrum s T)
    (e : Axis.SpectrumLevel v T) (hne : e ≠ Axis.resonance v T)
    (hc : ContinuousOn (Axis.table p w ψ u V f L e.1) {x | x ≠ 0}) :
    IntegrableOn (Axis.table p w ψ u V f L e.1) (puncture 1) := by
  have hn : e.1 ≠ Δ := fun h => hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hn with he|he
  · refine (integrableOn_zero (μ := volume) (s := puncture 1)).congr_fun ?_
      (puncture_measurable _)
    exact fun x hx => (below p w ψ u hp L he (norm_pos_iff.mp hx.1)).symm
  let H := Axis.channels p hu hp L
  refine local_channel H.ratio ?_ ?_ hc (H.scale e) (H.order e)
  · change 0 ≤ (b^(3:ℝ)*b^Δ)*b^(-e.1)
    positivity
  have hb := Smooth.base_one v
  have hb₀ := one_pos.trans hb
  change (b⁻¹)^3*((b^(3:ℝ)*b^Δ)*b^(-e.1)) < 1
  rw [show (b⁻¹)^3 = b^(-(3:ℝ)) by rw [Real.rpow_neg hb₀.le,inv_pow]; norm_cast,
    ← Real.rpow_add hb₀,← Real.rpow_add hb₀,← Real.rpow_add hb₀]
  exact Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)

variable {θ : Vector → Jet ℂ n} (hθ : Principal (V := V) (f := f) p w ψ u θ)
include hθ

theorem contact {x : Region (q+1)} (hx : x ∈ separated (q+1))
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin 2 → Jet ℂ n) (hy : c i = spin r n y) :
    ∃ ε > 0, IntegrableOn
      (fun z => nearby (incoming a M Y (lower a M ψ) (q+1)) (pad r n u) c i x z -
        θ z * mixed a M Y (lower a M ψ) (q+1) x c) (puncture ε) := by
  obtain ⟨T₀,h₀⟩ := spin_series p w ψ u V f hp.available c i y hy
    (K := {x}) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨L⟩ := hp.available.2 (max 3 T₀) (le_max_left _ _)
  have h := h₀ _ (le_max_right _ _) L
  obtain ⟨ε,he,hi⟩ := regular_remainder h (Set.mem_singleton x) (Axis.resonance v _)
    (fun e hn => channel_regular p w hu hp L e hn (h.continuous e))
  exact ⟨ε,he,hi.congr_fun (fun z hz => congrArg (_ - ·)
    (value_at p w hp hθ L hx c i y hy (norm_pos_iff.mp hz.1))) (puncture_measurable _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
