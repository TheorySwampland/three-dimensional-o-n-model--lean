module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Construction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Separate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A marker at each distinct site factors through the marginal
law on those sites, in every larger observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Filter Reference Stress Meet.Reading
open Recovery.Letter
open Equator.Rigid (normalizedLaw)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

open UniqueCFT.Report (Law)
open Meet.Restart (shift)
open Finset
variable {A : Type} [Fintype A] {ψ : RealTest} {ξ τ : ℝ}

def signs (W : Reader (A × Tag.Bits)) (l : Fin n → Fin 2) (i : Fin n → Site) (ω : Field 2) :=
  ∏ k, Field.marker W (l k) (shift (i k) ω)

def signal (e : Tag.Gain) (ξ : ℝ) (ψ : RealTest) (l : Fin n → Fin 2) (i : Fin n → Site) (ω : Field 2) :=
  ∏ k, e.val * Real.sin (ξ * ω (Reference.translate (i k) (componentTest (l k) ψ)))

theorem signs_table (W : Reader (A × Tag.Bits)) (l : Fin n → Fin 2)
    (i : Fin n → Site) (hi : Function.Injective i) (T : Finset Site) (hT : ∀ k, i k ∈ T)
    (c : ℝ) : ∃ g, value W T g = c • signs W l i := by
  let j : Fin n ↪ ↥T := ⟨fun k => ⟨i k,hT k⟩, fun _ _ h => hi (congrArg Subtype.val h)⟩
  let f (x : Fin n → A × Tag.Bits) := ∏ k, Tag.mark (l k) (x k)
  refine ⟨fun x => c * f (x ∘ j), ?_⟩
  funext ω
  have : Nonempty (A × Tag.Bits) := (W.law ω).nonempty
  let P (a : ↥T) := W.sensor.read ω a.val
  have hp : value W T (fun x => c * f (x ∘ j)) ω =
      c * (Law.array P).mean (fun x => f (x ∘ j)) := by
    rw [value,Law.mean,mul_sum]
    exact sum_congr rfl fun x _ => by
      change (c*f (x ∘ j))*probability W T x ω = c*(probability W T x ω * f (x ∘ j))
      ac_rfl
  rw [hp,Overlap.marginal]
  unfold f signs
  rw [Law.array_factor,Pi.smul_apply]
  rfl

theorem signal_eq (e : Tag.Gain) (hξ : 0 < ξ) (ψ : RealTest)
    (l : Fin n → Fin 2) (i : Fin n → Site) :
    (e.val * ξ)⁻¹ ^ n • signal e ξ ψ l i = Observation.word ξ (probes ψ l i) := by
  funext ω
  rw [Pi.smul_apply,smul_eq_mul,signal,Observation.word,probes,
    List.map_ofFn,List.prod_ofFn,show (e.val * ξ)⁻¹ ^ n = ∏ _k : Fin n, (e.val * ξ)⁻¹ by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  simp only [Function.comp_apply]
  rw [Observation.sine_eq hξ.ne']
  have he := e.pos
  field_simp

theorem signal_error (s : Radial.System Q Δ) (e : Tag.Gain) (W : Reader (A × Tag.Bits))
    (hw : Marked Q W ψ e.val ξ τ) (l : Fin n → Fin 2) (i : Fin n → Site) :
    lpNorm (signs W l i - signal e ξ ψ l i) 2 (normalizedLaw Q).toMeasure ≤
      Real.sqrt (2 * (n:ℝ) * τ) := by
  let g (j : Fin 2) (ω : Field 2) := e.val * Real.sin (ξ * ω (componentTest j ψ))
  have hv (f : SpinTest 2) : Measurable (fun ω : Field 2 => ω f) :=
    (continuous_eval_const f).measurable
  have hm (j : Fin 2) : Measurable (g j) :=
    (measurable_const.mul (measurable_const.mul (hv (componentTest j ψ))).sin)
  refine square_error (fun k => Field.marker W (l k) ∘ shift (i k)) (fun k => g (l k) ∘ shift (i k))
    (fun k => (marker_measurable _ _).comp (Meet.Restart.measurable_shift _))
    (fun k => (hm _).comp (Meet.Restart.measurable_shift _))
    (fun k ω => marker_le _ _ _) (fun k ω => (e.signal_le _).trans (by linarith only [e.lt])) ?_
  intro k
  have ht := Meet.Restart.preserving s.normalized (i k)
  refine le_trans ?_ (hw (l k))
  have hu := integral_map (μ := (normalizedLaw Q).toMeasure) ht.measurable.aemeasurable
    (((marker_measurable W (l k)).sub (hm (l k))).abs.aestronglyMeasurable)
  rw [ht.map_eq] at hu
  exact hu.symm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
