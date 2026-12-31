module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass

/-! Read the initial expansion against a fixed exterior observation.
The exterior condition is imposed on ordinary real moments. It passes
to a Fourier mode by absolute exponential integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Metric Critical
open Slot (Local Mass)
open Stress.Shear.Net.Law (memLp_product)
open QFTInfra.Foundation (Point)
open Packing (cube)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q d Δ σ : ℝ} {μ : FieldLaw 2}
    {Z : Field 2 → ℝ} {L : Table.Map (Local F u)} {g : Layout F u q} {η : Wide}

def Supported (q : ℝ) (f : SpinTest 2) : Prop :=
  tsupport ⇑f ⊆ closedBall 0 q

theorem Supported.compact {f : SpinTest 2} (h : Supported q f) : HasCompactSupport ⇑f :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h

def channels (f : SpinTest 2) (i : Fin 2) : RealTest := projectTest (N := 2) i f

structure Exterior (g : Layout F u q) (η : Wide) (d : ℝ) (μ : FieldLaw 2)
    (L : Table.Map (Local F u)) (Z : Field 2 → ℝ) : Prop where
  regular : FirstZero.RegularLaw μ
  moment : MemLp Z 2 μ.toMeasure
  vacuum : N.eval _ (Report.vacuum F u η) L = ∫ ω, Z ω ∂μ.toMeasure
  pair : ∀ (k : ℕ) (c : Fin k → Fin 2) (f : Fin 2 → RealTest),
    (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
      (∫ x, g.reading η (fun j => ⇑(f j)) d L c x ∂Measure.pi (fun _ => cube)) =
        ∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * Z ω ∂μ.toMeasure

namespace Exterior

variable (h : Exterior g η d μ L Z) {f : SpinTest 2}
include h

theorem power (hf : Supported q f) (k : ℕ) :
    (∑ c : Fin k → Fin 2, ∫ x, g.reading η (fun j => ⇑(channels f j)) d L c x
      ∂Measure.pi (fun _ => cube)) = ∫ ω, (ω f)^k * Z ω ∂μ.toMeasure := by
  have hs (j) : tsupport ⇑(channels f j) ⊆ closedBall 0 q :=
    (tsupport_projectTest_subset (N := 2) j f).trans hf
  let t (c : Fin k → Fin 2) (i : Fin k) : SpinTest 2 :=
    componentTest (c i) (channels f (c i))
  simp_rw [fun c => h.pair k c (channels f) hs]
  erw [← integral_finsetSum _ (fun c _ =>
    (memLp_product h.regular.products (t c)).integrable_mul h.moment)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change (∑ c, (∏ i, ω (t c i)) * Z ω) = (ω f)^k * Z ω
  rw [← sum_mul]
  refine congrArg (· * Z ω) ?_
  have he : ω f = ∑ j : Fin 2, ω (componentTest j (channels f j)) := by
    rw [← map_sum]
    exact congrArg ω (sum_component_project f).symm
  rw [he]
  simpa only [prod_const,card_univ,Fintype.card_fin] using (Fintype.prod_sum (κ := fun _ : Fin k => Fin 2)
    (fun _ j => ω (componentTest j (channels f j)))).symm

theorem series (hf : Supported q f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    HasSum (fun k : ℕ => phase a k / k.factorial *
      ∑ c : Fin k → Fin 2, ∫ x, g.reading η (fun j => ⇑(channels f j)) d L c x
        ∂Measure.pi (fun _ => cube))
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
  simp_rw [h.power hf]
  exact wave_moment h.regular h.moment hf.compact ha

end Exterior

theorem Layout.mode (g : Layout F u q) (η : Wide)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3) (hs : Placement.loss F η.val ≤ σ)
    {f : SpinTest 2} (hf : Supported q f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∃ Y : ℝ → Mass F u, AnalyticAt ℝ Y Δ ∧
      ∀ d, |d-Δ| ≤ σ → ∀ μ L Z, Exterior g η d μ L Z →
        N.eval _ (Y d) L = ∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure := by
  obtain ⟨Y,hY,he⟩ := g.initial η hσ hΔ hu hs (fun j => ⇑(channels f j))
    (fun j => (channels f j).continuous) (phase a) (phase_le ha)
  exact ⟨Y,hY,fun d hd μ L Z h => (he d hd L).unique (h.series hf ha)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
