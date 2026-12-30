module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Axis
import Mathlib.Tactic.Linarith

/-! The measurements at the fixed intermediate plane have the
packing price and the norm of the test at that plane. This also
handles all the histories deleted from the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Motion (Start)
open Selection.Network.Eliminate.Origin.Cap.Flow (cut cut_eq Reached)
open Thermal.Exclusion.Detection.Mixing (borel)

theorem score_start (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) (hx : ‖x‖ ≤ L) :
    Start ↑u E.X E.r (sites s) (budget E.M) L (E.score ρ s t x) := by
  intro ε hε
  have hlim := E.score_limit hρ hr hs x
  obtain ⟨d,hd,he⟩ := ((E.loaded hr hs).and
    (hlim.eventually (ball_mem_nhds _ (half_pos hε)))).exists
  obtain ⟨y,hy⟩ := (hd.ready hρ).reads
  have hz := (E.centre_clear hρ hr hs).pos
  have hp := radius_limit E.planes.top hz
  have h₀ : Tendsto (fun i => ((8*E.outer i:ℕ):ℝ)/E.N i) u (𝓝 (8*(128*E.b))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using E.outer_ratio.const_mul (8:ℝ)
  have ht := (time_order E.planes.top h₀ hp
    (by linarith only [E.far hρ,E.positive])).1
  have hm := test_limit hy hp x
  have hn := (E.C.norm (realTest E.j x)).eventually_le_const
    ((realTest_le E.j x).trans_lt (hx.trans_lt (lt_add_of_pos_right L hε)))
  refine Eventually.frequently ?_
  filter_upwards [hd,E.outer_large,ht,hn,hm.eventually (ball_mem_nhds _ (half_pos hε))]
    with i hi h₁ h₂ h₃ h₄
  obtain ⟨w,hwi,hwp,hwe⟩ := hi
  refine ⟨_,_,w,_,h₁,hwi,h₂,h₃,hwp,?_⟩
  rw [hwe,← Real.dist_eq]
  rw [E.test_apply hz hy] at he
  rw [dist_comm] at he
  exact (dist_triangle_right _ _ (⟪y,x⟫_ℂ).re).trans
    ((add_le_add he.le h₄.le).trans_eq (add_halves ε))

def path (ρ : ℝ) (x : H) (s : Slots) (t : ℝ) : ℝ :=
  E.score ρ s t (Contour.wave E.J E.l E.p (ρ*E.b) x t)

theorem path_start (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s)
    (hx : ‖Contour.wave E.J E.l E.p (ρ*E.b) x t‖ ≤ L) :
    Start ↑u E.X E.r (sites s) (budget E.M) L (cut (E.path ρ x) s t) := by
  by_cases hc : Reached s
  · rw [cut_eq hc]
    exact E.score_start hρ hr hs hx
  have hz : ‖(0:H)‖ ≤ L := (norm_zero.trans_le (norm_nonneg _)).trans hx
  rw [Flow.cut,ite_eq_right hc]
  simpa only [score,map_zero,mul_zero] using E.score_start hρ hr hs hz

theorem path_bound (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (x : H) :
    Start ↑u E.X E.r (sites s) (budget E.M) ‖x‖ (cut (E.path ρ x) s t) :=
  E.path_start hρ hr hs
    (Contour.wave_bound E.heats (mul_pos (by linarith only [hρ]) E.positive) ht x)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
