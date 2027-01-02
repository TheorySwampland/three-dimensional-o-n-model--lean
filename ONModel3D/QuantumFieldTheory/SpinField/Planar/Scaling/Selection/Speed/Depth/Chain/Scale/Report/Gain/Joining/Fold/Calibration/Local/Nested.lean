module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Nested

/-! Take the inner lattice limit on each restricted chart while retaining its support and its improved stopping price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Filter Finset Reference Growth
open Shield.Frontier.Letter (Register)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {ι α : Type} {l : Filter ι} {k : Filter α}
    {E₀ : ι × α → Experiment B m} {η C F : ℝ} {q₀ : Letters B}
    {hq : Trace.Strict q₀} {X : Type}

theorem restricted_of_nested
    (h : ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty →
      (S.card:ℝ)*(((width m:ℝ)^M)⁻¹)^i ≤ η →
      ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
        ∃ x z : ι → ℝ, Tendsto z l (𝓝 ((table q₀ hq S).mean g)) ∧
          Tendsto (fun t => sample (E₀ t) i S g - x t.1) (l.curry k) (𝓝 0) ∧
          ∀ᶠ a in l, ∃ n : ℕ, ∃ R : Register X, (∑ j ∈ range n, (R.stops j).card) ≤ S.card ∧
            Layer F L n (schedule (C*((width m:ℝ)^(i/2))⁻¹) ((((width m:ℝ)^M)⁻¹)^i)) 0 R (x a) (z a)) :
    RestrictedActual X (l.curry k) E₀ hq L M η C (F+1) := by
  intro i S hbox hS hi g hg
  obtain ⟨x,z,hz,hx,hl⟩ := h i S hbox hS hi g hg
  let e := fun t : ι × α => sample (E₀ t) i S g - x t.1
  have he : Tendsto e (l.curry k) (𝓝 0) := hx
  have hf : Tendsto Prod.fst (l.curry k) l := tendsto_fst.mono_left curry_le_prod
  refine ⟨fun t => z t.1 + e t,?_,?_⟩
  · simpa only [Function.comp_def,add_zero] using (hz.comp hf).add he
  have hm : ∀ᶠ t in l.curry k, |e t| ≤ 1 := he.abs.eventually_le_const (by simp)
  filter_upwards [hf.eventually hl,hm] with t ht ht'
  obtain ⟨n,R,hr,hl'⟩ := ht
  refine ⟨n,R,hr,?_⟩
  have hh := hl'.shift ht'
  rwa [show x t.1 + e t = sample (E₀ t) i S g by rw [add_comm]; exact sub_add_cancel _ _] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
