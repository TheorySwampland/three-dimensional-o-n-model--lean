module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Pin

/-! Release any mask on the same observed trial. The exceptional
pin values need a common null set for all bounded local tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

variable {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W]
    {Λ Γ T : Finset Site} {R L : ℕ} {w : Weight Λ W}
    {P : Sensor A 0 L} {D H : Evidence W} {E : Evidence (Word A R)}

variable {p : Project Λ W A R Γ} {μ : Measure (Word A R × Ω)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure w.law]

namespace Project

open Carrier
open Reflect.Trial (key)
open Stress.Fixed.Construction.Mesh.Root.Block (tile)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable [Nonempty A] {n t : ℕ} {ε : ℝ}
    {long : Finset Site → Evidence W} {nearby : Site → Finset Site → Evidence W}

set_option maxHeartbeats 600000 in
theorem release [MeasurableSpace.CountableOrCountablyGenerated (Tape A R Γ) (Tape A R Γ)]
    (hc : ∀ T ⊆ box R, Covers L Γ T) (ht : ∀ i ∈ box n, tile 0 L i ⊆ Γ)
    (hs : Stationary P μ) (hw : μ.map (record Γ) = w.law.map p.view)
    (hl : ∀ T ⊆ box R, p.Match (long T) (evidence A R L Γ T))
    (hn : ∀ i ∈ box n, ∀ T ⊆ box R, i ∈ T →
      p.Match (nearby i (T ∩ Trace.window t i)) (short A R L t i (T ∩ Trace.window t i)))
    (hp : ∀ i ∈ box n, ∀ T ⊆ box R, i ∈ T →
      Priced w (long T) (nearby i (T ∩ Trace.window t i)) (target L i ∘ p.view) ε) :
    Shielded P μ t n ε := by
  intro i hi
  refine ⟨fun S => p.predict w (nearby i S),?_⟩
  intro T hT hv
  let H := nearby i (T ∩ Trace.window t i)
  obtain ⟨Z,⟨C,hz⟩,hm,hp⟩ := hp i hi T hT hv
  let z := p.cost w (long T) H Z
  have hu : Check z C := test p hz
  have hf := hn i hi T hT hv
  have hw' : (∫ q, z (record Γ q) ∂μ) ≤ ε :=
    (mean (hl T hT) hf hz hw).trans_le hm
  have he := identify (hc T hT) hT hs hw (hl T hT)
  obtain ⟨s,hsub,hms,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  refine ⟨s.piecewise (fun _ => 2) (z ∘ record Γ),⟨max 2 C,?_,?_⟩,?_,?_⟩
  · exact measurable_const.piecewise hms (hu.1.comp (record_measurable Γ))
  · intro q
    by_cases h : q ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ h,abs_of_pos zero_lt_two]
      exact le_max_left _ _
    rw [Set.piecewise_eq_of_notMem _ _ _ h]
    exact (hu.2 _).trans (le_max_right _ _)
  · refine Eq.trans_le (integral_congr_ae ?_) hw'
    filter_upwards [ae_iff.mpr (show μ {q | ¬ q ∉ s} = 0 by simpa using hnull)] with q hq
    exact Set.piecewise_eq_of_notMem _ _ _ hq
  intro q f htest hd
  dsimp only
  rw [predict_key hf]
  by_cases h : q ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ h]
    have hg : Check (fun z : Tape A R Γ => f (setup z).2) 1 := htest.comp setup_measurable.snd
    unfold predict
    exact (abs_sub _ _).trans ((add_le_add (htest.mean _) (hg.mean _)).trans (by norm_num))
  have hq : row P Γ T q = p.reduced w (long T) (record Γ q) := by
    by_contra hn
    exact h (hsub hn)
  rw [Set.piecewise_eq_of_notMem _ _ _ h]
  exact compare_local (ht i hi) q hq (compare hz hp _) htest hd

end Project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
