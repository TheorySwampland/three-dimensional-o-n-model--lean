module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension

/-! A common row threshold for all possible integer observation widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram Reheat
open Infrared (zoom)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {η c C : ℝ} {G : ℝ → ℝ} {s : ℕ → ℝ}

open Critical.Interaction QFTInfra.Foundation QFTInfra.CFT

/-- A scale chosen after the temperature row may be any positive integer up to L
times the original width. If its relative size diverges, an infrared realization
with that exact integer observation width survives along a subsequence. -/
theorem extract (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c)
    (hend : ∀ Y ∈ Infrared.cluster P G,
      Scales Y (axisDimension Y) ∧ Conformal (componentKernel Y) (axisDimension Y)) :
    ∃ good : ℕ → ℕ → Prop, (∀ L, ∀ᶠ j in atTop, good L j) ∧
      ∀ L v R : ℕ → ℕ, (∀ i, good (L i) (v i)) → (∀ i, 0 < R i) →
      (∀ i, R i ≤ L i * u (v i)) → Tendsto (fun i => (R i:ℝ) / u (v i)) atTop atTop →
      ∃ (k : ℕ → ℕ) (Y : FieldLaw 2), StrictMono k ∧ Y ∈ Infrared.cluster P G ∧
        ∃ M : Scale S Y (axisDimension Y), M.u = R ∘ k ∧
          M.β = (fun i => temperature betaChi T (u (v (k i))) q) ∧
          M.law = (fun i => row T q (u (v (k i)))) ∧
          ∃ μ, ∃ r : Bond.Radial Y (axisDimension Y) μ, ∃ e, RadialData r e := by
  obtain ⟨good,he,hd⟩ := select_rows hS h hT hq hz hl hg ho.strict.gap hc ho.strict.positive width_pos
  refine ⟨fun L j => ∀ i ∈ Finset.range (L+1), good i j,fun L =>
    (eventually_all_finset _).mpr fun i _ => he i,?_⟩
  intro L v R hv hR hL ht
  obtain ⟨a,ha,ha',hw⟩ := choose_width h.pos hL ht
  obtain ⟨k,Y,hk,hy,_⟩ := ho.extract (R := width ∘ a)
    (Eventually.of_forall fun _ => width_pos _)
  have hY : Y ∈ Infrared.cluster P G := ⟨width ∘ a ∘ k,
    width_top.comp (ha.comp hk.tendsto_atTop),hy.1⟩
  have hD := hd (a ∘ k) (v ∘ k) (ha.comp hk.tendsto_atTop)
    (fun i => hv (k i) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (ha' _)))) Y hy.1
  have hr := hD.realization ho.strict.positive
  obtain ⟨hs,hc'⟩ := hend Y hY
  let M : Scale S Y (axisDimension Y) :=
    ⟨hS,hs,_,_,_,R ∘ k,fun i => hR (k i),hr,hw.comp hk.tendsto_atTop⟩
  obtain ⟨ε,hε,hm⟩ := ho.dimension_margin fun Y hY => ⟨_,(hend Y hY).1⟩
  obtain ⟨lo,up⟩ := hm Y hY _ hs
  have hs' : Y ∈ family S := ⟨_,_,_,hr⟩
  obtain ⟨μ,r,hd'⟩ := infrared_data hg ho.strict.gap hc hS hs' hs
    (by linarith only [lo,hε]) (by linarith only [up,hε]) hc'
  exact ⟨k,Y,hk,hY,M,rfl,rfl,rfl,μ,r,_,hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
