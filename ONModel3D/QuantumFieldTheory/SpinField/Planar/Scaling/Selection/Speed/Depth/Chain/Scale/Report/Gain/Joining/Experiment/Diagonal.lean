module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Profiles

/-! Visit every requested depth with room for the subsequent measurements.
The diagonal also satisfies an arbitrary fixed-depth approximation at each index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter
open Carrier.Spin.Drive (Spans)

namespace Profile

variable {ι : Type} {F : Filter ι} {l : Filter ℕ} {a K : ι → ℕ}

theorem diagonal [F.NeBot] [l.IsCountablyGenerated] (h : Spans l F a K)
    (hk : Tendsto K F atTop) (d : ℕ → ℕ) {P : ℕ → ℕ → Prop}
    (hp : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ (o t : ℕ → ℕ), Spans l atTop o t ∧ Tendsto t atTop atTop ∧
      (∀ n, n+d n+1 ≤ t n) ∧ ∀ n i, i ≤ 3*t n+1 → P n (o n+i) := by
  obtain ⟨s,hs,hb⟩ := l.exists_antitone_seq
  have he (n : ℕ) : ∃ j, n+d n+1 ≤ K j ∧
      ∀ i ≤ 3*K j+1, a j+i ∈ s n ∧ P n (a j+i) := by
    have hn : ∀ᶠ i in l, i ∈ s n := hb.mpr ⟨n,Set.Subset.rfl⟩
    exact ((hk.eventually (eventually_ge_atTop _)).and (h _ (hn.and (hp n)))).exists
  choose f hf using he
  refine ⟨a ∘ f,K ∘ f,?_,?_,fun n => (hf n).1,fun n i hi => ((hf n).2 i hi).2⟩
  · intro R hR
    obtain ⟨n,hn⟩ := hb.mp hR
    filter_upwards [eventually_ge_atTop n] with j hj
    exact fun i hi => hn (hs hj ((hf j).2 i hi).1)
  exact tendsto_atTop_mono (fun n => show n ≤ K (f n) by have := (hf n).1; omega)
    tendsto_id

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
