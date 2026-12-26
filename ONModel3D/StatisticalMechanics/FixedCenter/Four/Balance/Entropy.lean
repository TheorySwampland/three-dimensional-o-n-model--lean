module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Law
import Mathlib.Tactic

/-! Push the entropy inequality to a snapshot at an arbitrary mesh node. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream

theorem entropy_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ ν : Measure Ω} {ρ : Measure Ξ} {f : Ω → Ξ} {B : ℝ}
    (he : Shift.Entropy ν μ B) (hf : MeasurePreserving f μ ρ) :
    Shift.Entropy (ν.map f) ρ B := by
  intro F U hF hU h
  have hm := hf.measurable.aemeasurable (μ := ν)
  rw [integral_map hm hU.aestronglyMeasurable]
  exact he (hF.comp hf) (hU.comp_aemeasurable hm) (ae_of_ae_map hm h)

variable {N : ℕ+} {V E : Type} {m n : ℕ}

def snapshot (k : ℕ) (ω : World N V E m) := now ω k

theorem continuous_snapshot (k : ℕ) :
    Continuous (snapshot (N := N) (V := V) (E := E) (m := m) k) :=
  continuous_fst.prodMk ((Mesh.continuous_X _).comp continuous_snd)

variable [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph N V E) {b : ℝ}

theorem snapshot_preserving (hb : 0 < b) (hn : 0 < n) {k : ℕ} (hk : k ≤ 2*n) :
    MeasurePreserving (snapshot k) (G.law (2*n) (Ito.size b n)) (G.snap (Ito.time b n k)) := by
  have hu : MeasurePreserving (fun W => Mesh.X W k)
      (Mesh.law (2*n) (Index E) (Ito.size b n)) (Mesh.step (Index E) (Ito.time b n k)) :=
    ⟨(Mesh.continuous_X k).measurable,Mesh.map_X _ _ (Ito.size_pos hb hn) hk⟩
  exact (MeasurePreserving.id G.pool).prod hu

theorem entropy_snapshot (hb : 0 < b) (hn : 0 < n) {k : ℕ} (hk : k ≤ 2*n)
    {ν : Measure (World N V E (2*n))} {B : ℝ}
    (he : Shift.Entropy ν (G.law (2*n) (Ito.size b n)) B) :
    Shift.Entropy (ν.map (snapshot k)) (G.snap (Ito.time b n k)) B :=
  entropy_map he (snapshot_preserving G hb hn hk)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
