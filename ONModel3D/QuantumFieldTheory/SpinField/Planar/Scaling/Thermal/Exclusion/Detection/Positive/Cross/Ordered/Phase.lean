module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cofinal

/-! Uniform exterior comparison removes the auxiliary ultrafilter
at infinity. It applies to both bounded real components of a phase
observable while leaving the order of the two inner limits intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered

open Filter MeasureTheory StatisticalMechanics
open scoped Topology
open Critical Uniqueness
open Wall (Pair vacuum)
open Wall.Separation
open Wall.Separation.Distance (Uniform integral_one)
open Delete.Exterior (limits)

open Phase (part complex_zero component_test)

variable {ι : Type} {l : Filter ι} {m : Filter ℕ} {w : Filter ℝ} [w.NeBot]
  {j : ι → ℕ} {f : ℝ × ℕ × ι → Pair}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {t : ℝ} (h : Realizes ν S p u Q)
  (hS : IsRawField S) (hj : Tendsto j l atTop)
  (hw : w ≤ atTop) (hu : Uniform l m (u ∘ j) f)
  (hm : Tendsto (fun z => ∫ σ, (f z).source σ ∂vacuum) (limits l m) (𝓝 1))

include hS hj hw hu hm

theorem phase_limit (ht : 0 < t) (g : Annulus t) {b : ℂ}
    (hb : Tendsto (Dose.Uniform.phase h (fun z => j z.2.2) f g.val) (w.curry (m.curry l)) (𝓝 b)) :
    Tendsto (Dose.Uniform.phase h (fun z => j z.2.2) f g.val) (limits l m) (𝓝 b) := by
  have hv : Tendsto (fun z => ∫ _ : SpinConfiguration 2, (1:ℝ) ∂(fieldMeasure (f z)).toMeasure)
      (limits l m) (𝓝 1) := hm.congr fun z =>
    ((integral_one (f z)).trans (Detection.total _)).symm
  have hs : Tendsto Prod.snd (m.curry l) l := tendsto_snd.mono_left curry_le_prod
  apply tendsto_sub_nhds_zero_iff.mp
  refine complex_zero fun e => ?_
  let F := Phase.component h j e g
  have h₁ : Tendsto (fun z => ∫ σ, F z.2.2 σ ∂(fieldMeasure (f z)).toMeasure)
      (w.curry (m.curry l)) (𝓝 ((part e b + 1)/2)) := by
    refine (((((part e).continuous.tendsto b).comp hb).add
      (hv.mono_left (refine_distance hw))).div_const 2).congr fun z => ?_
    rw [Function.comp_apply,Phase.integral_part h hS f g z e,sub_add_cancel,
      mul_div_cancel_left₀ _ (by norm_num)]
    rfl
  have h₂ := hu.cofinal (g := id) (tendsto_id.mono_left hw)
    (X := fun z => F z.2) (by positivity : 0 < t*3)
    (hs.eventually (component_test h hj ht e g)) h₁
  have h₃ := ((h₂.const_mul 2).sub hv).sub_const (part e b)
  rw [show 2 * ((part e b + 1)/2) - 1 - part e b = 0 by ring] at h₃
  refine h₃.congr fun z => ?_
  rw [map_sub,Phase.integral_part h hS f g z e]
  rfl

theorem magnetic
    (hs : Exclusion.Magnetic (w.curry (m.curry l)) (fun z => j z.2.2) f h) :
    Exclusion.Magnetic (limits l m) (fun z => j z.2.2) f h := by
  intro t ht
  obtain ⟨M,h₁,h₂⟩ := hs t ht
  exact ⟨M,h₁,fun g => phase_limit h hS hj hw hu hm ht g (h₂ g)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered
end
