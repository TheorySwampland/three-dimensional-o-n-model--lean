module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension
import Mathlib.Tactic.Ring

/-! Both magnetic colors are measured on one row. Their common
normalization converges along the given orbit of physical radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Reheat (zoomMesh zoomUnit)
open Removal (amount response)
variable {P Q : FieldLaw 2} {η : ℝ}

def Matched (hS : IsRawField S) (a z : ℕ → Spacing) (Δ : ℝ) (L : ℕ → Infrared.Row)
    (G : ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ (t : Spacing) (i : ℕ),
    (1/2 : ℝ) • (sample hS (a i) (z i) (word ((pair 0).place Δ t 0)) +
      sample hS (a i) (z i) (word ((pair 1).place Δ t 0))) =
      factor Δ t G (u i) • (L i).test G Correlation.outer (t.val * u i)

theorem matched {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : RealTest}
    {T : ℕ → ℝ} {q : ℝ} {n : ℕ → ℕ} (hS : IsRawField S) (h : HeatedLimit ν S p T q n Q P)
    (v : ℕ → ℕ) (Δ : ℝ) (hu : ∀ i, 0 < u i) (hg : ∀ x, 0 < x → 0 < G x) :
    Matched hS (fun i => zoomMesh (u i) (hu i) (reciprocal (n (v i)) (h.pos (v i))))
      (fun i => zoomUnit (probeUnit ν S p (reciprocal (n (v i)) (h.pos (v i)))) (hg _ (hu i)))
      Δ (h.lattice hS ∘ v) G u :=
  fun t i => test hS (probeUnit ν S p) _ _ t (hu i) (hg _ (hu i))
    (hg _ (mul_pos t.property (hu i)))

theorem zero (hS : IsRawField S) (a z : ℕ → Spacing) (Δ : ℝ) (i : ℕ)
    (P : Stress.Multiple.Expansion.Window.Block) :
    amount hS Δ a z 0 i P = sample hS (a i) (z i) (word P) := by
  have hm : scaledMesh (beat 0) (a i) = a i := by
    ext
    simp [scaledMesh,beat,Correlation.tick]
  have hz : scaledUnit Δ (beat 0) (z i) = z i := by
    ext
    simp [scaledUnit,beat,Correlation.tick]
  rw [amount,hm,hz]

theorem observation (L : ℕ → Infrared.Row) (G : ℝ → ℝ) (H : Dipole)
    (r u w : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    linearPair (L i).state (source L G H r w i)
      ((L i).test G Correlation.outer (t*u i)) =
      measured L G H Correlation.outer r u w t i := by
  change (∫ σ, w i * (L i).probe G H (r i) σ *
    (L i).test G Correlation.outer (t*u i) σ ∂(L i).state.toMeasure) = _
  simp_rw [mul_assoc (w i)]
  rw [integral_const_mul,Infrared.Row.probe,Infrared.Row.test,integral_inner_outer]
  rfl

variable {hS : IsRawField S}

theorem Matched.read (h : Matched hS a z Δ L G u) (H : Dipole) (r w : ℕ → ℝ)
    (t : Spacing) (i : ℕ) :
    (response hS Δ a z L G H r w ((pair 0).place Δ t 0) 0 i +
      response hS Δ a z L G H r w ((pair 1).place Δ t 0) 0 i) / 2 =
      factor Δ t G (u i) * measured L G H Correlation.outer r u w t.val i := by
  have he := congrArg (linearPair (L i).state (source L G H r w i)) (h t i)
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,observation] at he
  rw [response,response,zero,zero,← he]
  rw [one_div,mul_comm,div_eq_mul_inv]
  rfl

theorem ratio (ho : Reheat.Orbit P G η) (hu : Tendsto u atTop atTop)
    (hy : Tendsto (zoom P G ∘ u) atTop (𝓝 Q)) (hs : Scales Q Δ) (t : Spacing) :
    Tendsto (factor Δ t G ∘ u) atTop (𝓝 1) := by
  have he := (ho.ratio_at_limit hu hy t.property).const_mul (t.val ^ (2*Δ))
  rw [ho.power ⟨u,hu,hy⟩ hs _ t.property,← Real.rpow_add t.property,
    show 2*Δ + -2*Δ = 0 by ring,Real.rpow_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector
end
