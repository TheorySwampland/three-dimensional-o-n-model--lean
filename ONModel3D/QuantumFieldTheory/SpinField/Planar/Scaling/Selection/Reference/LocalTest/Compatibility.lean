module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Bayes

/-! Assemble formal deletion and insertion from the two finite exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Action Action.Series

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {F : ι → MvPowerSeries ι ℝ}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {u : Site → Density ι e}

/-- The only posterior readings needed for single-site insertion and deletion.
Each test after the backward substitution is read against the specified finite
exterior word and the local formal density before division. -/
structure Agreement (F : ι → MvPowerSeries ι ℝ)
    (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (u : Site → Density ι e) : Prop where
  omit_site : ∀ i (S : Finset Site), parent K i ∉ S → ∀ x (f : regular hk) d,
    (u (parent K i)).report S x (backward F T (lift ((u i).gamma i) (Series.embed f))) d =
      (u (parent K i)).report S x (backward F T (Series.embed f)) d
  output : ∀ i (S : Finset Site), i ∉ S → ∀ y x (f : regular hk) d,
    (u i).report S y (linear ((label (hk := hk)).mark {i} x) (backward F T (Series.embed f))) d =
      (u i).report S y (backward F T (Series.embed ((label (hk := hk)).pull K {i} x f))) d

theorem Agreement.posterior (h : Agreement F T u) (hc : Mixing.Interior K) (hb : 2 ≤ b) :
    Conditioning F T (fun i => (u i).gamma i) (parent K) ∧
      Insertion F T (fun i => (u i).gamma i) (label (hk := hk)) K := by
  constructor
  · refine ⟨root hc hb,fun i f => (u i).repeated i _,fun i f => ?_⟩
    rw [(u (parent K i)).report_eq]
    exact fun S hi x d => h.omit_site i S hi x f d
  refine ⟨fun {i S} hi x f => ?_,fun i x f => ?_⟩
  · rw [← linear_embed]
    exact (u i).skip hi x _
  rw [(u i).report_eq]
  exact fun S hi y d => h.output i S hi y x f d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
