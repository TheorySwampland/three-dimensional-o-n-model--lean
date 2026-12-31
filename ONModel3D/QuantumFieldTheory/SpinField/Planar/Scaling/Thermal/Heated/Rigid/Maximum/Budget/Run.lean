module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Budget.Select

/-! Diagonalize the primary maximum against the infrared row thresholds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter
open NonGaussian (betaChi)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {η : ℝ}

theorem good_run (b : Insertion.Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hg : Reheat.Strict (Reheat.profile P) η) (hL : Large P)
    (good : ℕ → ℕ → Prop) (he : ∀ L, ∀ᶠ i in atTop, good L i) :
    ∃ (s : Run ν) (v : ℕ → ℕ), s.n = u ∘ v ∧ ∀ i, good (s.L i) (v i) := by
  choose L v hv hd using fun j => pick_datum b h hz hg hL good he (j+1) (Nat.succ_pos j)
  have ht : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  exact ⟨⟨u ∘ v,L,_,ht,fun i => Classical.choice (hd i)⟩,v,rfl,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
