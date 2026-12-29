module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk

/-! Predictions on a bounded patch can be implemented by digit
operators on that very patch, to arbitrary accuracy on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Filter MeasureTheory
open Scaling.Equator.Plane (Bit block)
open Scaling.Equator.Plane.Bridge.Bits (table table_le)
open Scaling.Equator.Contact.Outer.Entry (observe observe_comap)
open Scaling.Equator.Contact.Outer.Entry.Reveal (digits seen)
open Block.Refresh (clip clip_ae clip_bound)
open UniqueCFT.Entropy
open Hole (Reading)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Y : Ω → ℝ}

theorem digit (ν : ProbabilityMeasure Ω) (hy : Measurable Y) (hb : ∀ σ, |Y σ| ≤ 1)
    (s : Finset Bit) :
    ∃ r : Reading, r.s = s ∧ r.value =ᵐ[ν.toMeasure] ν.toMeasure[Y | table s] := by
  have hm : Measurable[table s] (ν.toMeasure[Y | table s]) :=
    stronglyMeasurable_condExp.measurable
  have hd := hm.mono (observe_comap s).ge le_rfl
  obtain ⟨f,_,he⟩ := Measurable.exists_eq_measurable_comp (f := observe s) hd
  refine ⟨⟨s,clip ∘ f,fun _ => clip_bound _⟩,rfl,?_⟩
  refine EventuallyEq.trans ?_ (clip_ae (μ := ν.toMeasure) (table_le s) hy hb)
  rw [he]
  exact EventuallyEq.rfl

theorem approximate (ν : ProbabilityMeasure Ω) (hy : Measurable Y) (hb : ∀ σ, |Y σ| ≤ 1)
    (A : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : Reading) (k : ℕ), r.s = block k A ∧
      (∫ σ, (r.value σ - (ν.toMeasure[Y | seen A]) σ)^2 ∂ν.toMeasure) < ε := by
  have hi : MemLp Y 2 ν.toMeasure := MemLp.of_bound hy.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb σ))
  have ht := (digits ν.toMeasure A).project hi (Z := fun _ => Y) (fun _ => hi)
    ⟨hi,fun _ => hi,by simp⟩
  obtain ⟨k,hk⟩ := (ht.limit.eventually_lt_const hε).exists
  obtain ⟨r,hr,he⟩ := digit ν hy hb (block k A)
  refine ⟨r,k,hr,lt_of_eq_of_lt (integral_congr_ae ?_) hk⟩
  filter_upwards [he] with σ hσ
  simp only [Function.comp_apply,id_eq,hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
