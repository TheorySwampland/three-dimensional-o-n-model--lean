module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare each conditional true cell to a single prediction using
only the local reports and the prescribed local spin pins. This
controls both the relative redraw density and the mixed free increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat Exterior)
open Angle.Chart (conditional)
open Reflect.Trial (posterior_stays)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial (key)
open Angle (AccurateAt TruncatesAt)

def Shielded (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) (t n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, ∃ B : Finset Site → Word A R × Ω → (Ω → ℝ) → ℝ,
    ∀ T ⊆ box R, i ∈ T →
      ∃ Z : Word A R × Ω → ℝ, (∃ C, Stress.Fixed.Gap.Report.Test Z C) ∧
        (∫ q, Z q ∂μ) ≤ E ∧
        ∀ q : Word A R × Ω, ∀ f : Ω → ℝ, Stress.Fixed.Gap.Report.Test f 1 →
          DependsOn f (tile 0 L i : Set Site) →
          |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
            B (T ∩ Trace.window t i) (key L t T i q) f| ≤ Z q

variable {E : ℝ}

omit [MeasurableSingletonClass A] [IsProbabilityMeasure μ] in
theorem Shielded.compare (h : Shielded P μ t n E) (he : 0 ≤ E) : CompareAt P μ t n (2*E) := by
  intro i hi T hT hv
  obtain ⟨B,hB⟩ := h i hi
  obtain ⟨Z,hz,hm,hc⟩ := hB T hT hv
  refine ⟨Z,hz,hm.trans (by linarith only [he]),?_⟩
  intro q q' hq f hf hs
  refine (abs_sub_le _ (B (T ∩ Trace.window t i) (key L t T i q) f) _).trans
    (add_le_add (hc q f hf hs) ?_)
  rw [hq,abs_sub_comm]
  exact hc q' f hf hs

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem key_inter (q : Word A R × Ω) :
    key L t (T ∩ Trace.window t i) i q = key L t T i q := by
  have hh : Trace.window t i \ (T ∩ Trace.window t i) = Trace.window t i \ T := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  unfold Trace.window at hh
  unfold key Trace.window
  rw [hh]

omit [MeasurableSingletonClass A] in
theorem Shielded.pin (h : Shielded P μ t n E) : PinAt P μ t n (2*E) := by
  intro i hi T hT hv
  obtain ⟨B,hB⟩ := h i hi
  obtain ⟨Z,⟨C,hz⟩,hm,hc⟩ := hB T hT hv
  obtain ⟨Z',⟨C',hz'⟩,hm',hc'⟩ := hB (T ∩ Trace.window t i)
    (Finset.inter_subset_left.trans hT) (Finset.mem_inter.mpr ⟨hv,Trace.window_self t i⟩)
  refine ⟨fun q => Z q + Z' q,⟨C+C',hz.1.add hz'.1,
    fun q => (abs_add_le _ _).trans (add_le_add (hz.2 q) (hz'.2 q))⟩,?_,?_⟩
  · rw [integral_add (hz.integrable _) (hz'.integrable _),two_mul]
    exact add_le_add hm hm'
  intro q f hf hs
  refine (abs_sub_le _ (B (T ∩ Trace.window t i) (key L t T i q) f) _).trans
    (add_le_add (hc q f hf hs) ?_)
  rw [abs_sub_comm]
  have h₁ := hc' q f hf hs
  rw [key_inter,Finset.inter_assoc,Finset.inter_self] at h₁
  exact h₁

theorem Shielded.prices (h : Shielded P μ t n (E/4)) (he : 0 ≤ E)
    (hp : Reported ν p P κ δ) (hs : Stationary P μ) (ht : 1 ≤ t) (hn : n ≤ R) (u : ℕ) :
    AccurateAt P μ u t n E ∧ TruncatesAt P μ t n E := by
  have ha := (h.compare (by positivity)).accurate hp hs hn u
  have hb := h.pin.truncates hp hs (by positivity) ht
  rw [show 2*(2*(E/4)) = E by linarith] at ha hb
  exact ⟨ha,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
