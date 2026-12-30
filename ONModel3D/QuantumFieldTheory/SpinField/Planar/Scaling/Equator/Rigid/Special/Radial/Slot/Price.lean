module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every loaded table admits a physical reading. The normalizing
powers on the individual stress slots can be pulled out of that
reading before the independent widths are sent to zero. -/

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

open Thermal.Exclusion.Detection.Positive.Cross (stepped previous)
open Thermal.Exclusion.Detection
open Planar.Stress.Fixed.Construction.WallGate (cost_inner)

section
omit [CompleteSpace H] [CompleteSpace P.E]

theorem outer_large : ∀ᶠ i in u, 2 ≤ E.outer i := by
  have hb : 0 < 128*E.b := mul_pos (by norm_num) E.positive
  filter_upwards [stepped hb (previous E.planes.top hb E.outer_ratio)] with i hi
  omega

variable {E} {Z : Table}

theorem Loaded.price (h : E.Loaded s Z) :
    ∃ B > (0:ℝ), Mixing.Priced ↑u E.outer (E.family Z) B := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  have hm := Window.budget_pos E.templates.size.2.2.1
  have h₁ := Packing.density_nonneg (mul_nonneg hC.le hm.le) s
  have h₂ := E.setup.positive
  refine ⟨Packing.density (C*budget E.M) s * (C*E.A) + 1,by positivity,?_⟩
  filter_upwards [h,E.setup.priced,E.outer_large] with i hi hx hr
  obtain ⟨w,hw,hp,he⟩ := hi
  rw [← he]
  exact ⟨w.bounded,w.support hw,(Selection.Network.Eliminate.Origin.Cap.price w hC hc hr hw h₂.le hx.2.2 hp).trans
    (le_add_of_nonneg_right zero_le_one)⟩

theorem Loaded.ready (h : E.Loaded s Z) (hρ : 2^32 < ρ) : E.ready (ρ*E.b/4) Z := by
  obtain ⟨B,hB,hp⟩ := h.price
  exact ⟨_,_,_,mul_pos (by norm_num) E.positive,E.outer_ratio,hB,hp,
    by linarith only [E.positive,E.far hρ]⟩

end
variable {E} {Z : Table}

theorem test_smul (h : E.ready t Z) (a : ℝ) (ha : E.ready t (a • Z)) (x : H) :
    E.test t (a • Z) x = a * E.test t Z x := by
  refine (E.dense t).induction ?_ ?_ x
  · rintro x ⟨Λ,hx⟩
    rw [← hx.apply _ ha,← hx.apply _ h,map_smul,smul_eq_mul]
  · exact isClosed_eq (E.test t _).continuous (continuous_const.mul (E.test t Z).continuous)

variable (E)

def score (ρ : ℝ) (s : Slots) (t : ℝ) (x : H) : ℝ :=
  (E.b^3)^s.length * E.mixed (ρ*E.b/4) (labels s) (centre E.b s ρ t) x

theorem score_limit (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) (x : H) :
    Tendsto (fun e => E.test (ρ*E.b/4) (E.line ρ t s e) x) (𝓝[>] 0) (𝓝 (E.score ρ s t x)) := by
  have hz := E.centre_clear hρ hr hs
  obtain ⟨_,_,h⟩ := E.test_array hz
  have ht : Tendsto (fun e : ℝ => (centre E.b s ρ t,fun _ : Fin s.length => e))
      (𝓝[>] 0) (𝓝 (centre E.b s ρ t) ×ˢ fine s.length) :=
    tendsto_const_nhds.prodMk fine_diagonal
  refine (((E.limit hz (labels s) x).comp fine_diagonal).const_mul ((E.b^3)^s.length)).congr' ?_
  filter_upwards [E.loaded hr hs,ht.eventually h] with e he hy
  have h₁ := he.ready hρ
  rw [line,E.probes_array] at h₁ ⊢
  exact (test_smul (hy (labels s)).1 _ h₁ x).symm

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
