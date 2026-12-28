module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.TransferHeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Far.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Tail

/-! The same amount estimate controls every continuum table. All
limits are taken at a fixed finite cutoff and a fixed physical spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {k n : ℕ} {M L c d E : ℝ} {W : Grid.Window} {m : ℕ → ℕ}

private theorem included {hk : 1 ≤ (k:ℝ)} {a : Spacing} {x : Point 2}
    {t : Grid.Net.Public (Grid.heights k d)} {i : Fin n → Grid.Net.Index k M}
    (ν : Grid.Law) (V : Grid.Window) (ℓ : ℕ) (y : Point 2) (g : SpinGroup 3) (η : Height.Label) :
    Grid.Included (Sensor.table W (Grid.heights k d) k hk M Δ a x t).layout L n i ↔
      Grid.Included (row V ν k d ℓ M y g η) L n i := by
  simp only [Grid.Included,Table.layout,Sensor.table,Table.scalar,row,Grid.Net.table,
    ← Grid.turn_sub,Geometry.interaction_radius,Grid.turn_radius]

theorem agreement (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (hc : Limit.Unit ν z Δ c m)
    (hk : 1 ≤ (k:ℝ)) (hl : 4 ≤ (k:ℝ)) (hL : 1 ≤ L) (hle : L ≤ M)
    (he : 0 ≤ E) (hs : ∀ᶠ ℓ : ℕ in atTop, Estimate ν W k d ℓ hle E)
    (a : Spacing) (x : Point 2) :
    Agreement (Limit.window W c) (Grid.heights k d) k hk hle Δ a x μ E := by
  let U := Limit.window W c
  let H := Grid.heights k d
  let T := Sensor.table U H k hk M Δ a x
  let V := Sensor.table U H k hk L Δ a x
  let e := Grid.Net.includeIndex k hle
  have hm := regular hν hS h
  have hd := Sensor.design U H k hk a x (hL.trans hle) hm h.reconstruction h.dilation
  have hv := Sensor.design U H k hk a x hL hm h.reconstruction h.dilation
  have ht : ∀ᶠ j in atTop, 4 ≤ (m j : ℝ) ∧ Estimate ν W k d (m j) hle E := by
    filter_upwards [hc.indices.tendsto_atTop.eventually (eventually_ge_atTop 4),
      hc.indices.tendsto_atTop.eventually hs] with j hj hh
    exact ⟨by exact_mod_cast hj,hh⟩
  let P := Root.offsetLaw.toMeasure
  let Q := (uniformGroup 3).toMeasure
  let R := Height.law.toMeasure
  constructor
  · rintro n hn hn' i ⟨t,hi⟩ b
    let Y (p : Grid.Net.Public H) (ω : Field 2) :=
      (T p).read μ n (e ∘ i) b ω - (V p).read μ n i b ω
    have hy : Measurable Y.uncurry :=
      (hd.measurable.read μ n (e ∘ i) b).sub (hv.measurable.read μ n i b)
    have hi' (p) : Integrable (Y p) μ.toMeasure :=
      (((hd.valid p).memLp n (e ∘ i) b).sub
        ((hv.valid p).memLp n i b)).integrable (by norm_num)
    refine Mean.of_height (P := P) (Q := Q) (R := R) (X := Y) hy hi' he ?_
    intro y g
    let f (j : ℕ) (η : Height.Label) :=
      ∫ σ, |value ν (row W ν k d (m j) M y g η) n (e ∘ i) b σ -
        value ν (row W ν k d (m j) L y g η) n i b σ| ∂ν.toMeasure
    refine ⟨f,fun _ _ => integral_nonneg fun _ => abs_nonneg _,?_,
      fun η => limit_near hν hS h hc W H hk hl hL hle a x (y,g,η) i b⟩
    filter_upwards [ht] with j hj
    exact ⟨integrable_close (W := W) (d := d) hν hl hj.1 hL hle y g i b,
      (hj.2 y g n (by omega)).1 i ⟨t.2.2,(included ν W (m j) y g t.2.2).mp hi⟩ b⟩
  · rintro n hn hn' i ⟨t,hi,hf⟩ b
    let Y (p : Grid.Net.Public H) (ω : Field 2) := (T p).read μ n i b ω
    have hy : Measurable Y.uncurry := hd.measurable.read μ n i b
    have hi' (p) : Integrable (Y p) μ.toMeasure :=
      ((hd.valid p).memLp n i b).integrable (by norm_num)
    refine Mean.of_height (P := P) (Q := Q) (R := R) (X := Y) hy hi' he ?_
    intro y g
    let f (j : ℕ) (η : Height.Label) :=
      ∫ σ, |value ν (row W ν k d (m j) M y g η) n i b σ| ∂ν.toMeasure
    refine ⟨f,fun _ _ => integral_nonneg fun _ => abs_nonneg _,?_,
      fun η => limit_far hν hS h hc W H hk hl (hL.trans hle) a x (y,g,η) i b⟩
    filter_upwards [ht] with j hj
    refine ⟨integrable_tail (W := W) (d := d) hν hl hj.1 (hL.trans hle) y g i b,
      (hj.2 y g n (by omega)).2 i ⟨t.2.2,?_,?_⟩ b⟩
    · exact (included ν W (m j) y g t.2.2).mp hi
    · intro hh
      refine hf ((included ν W (m j) y g t.2.2).mpr ?_)
      have h₀ := (included ν W (m j) y g t.2.2).mp hi
      exact ⟨h₀.1,h₀.2.1,hh⟩

theorem Source.uniformDecay (hs : Source ν W k d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (hc : Limit.Unit ν z Δ c m)
    (hk : 1 ≤ (k:ℝ)) (hl : 4 ≤ (k:ℝ)) :
    UniformDecay (Limit.window W c) (Grid.heights k d) k hk Δ μ := by
  obtain ⟨D,q,hD,hq,ht⟩ := hs
  refine ⟨D,q,hD,hq,fun a x L M hL hle hM => ?_⟩
  exact agreement hν hS h hc hk hl hL hle (by positivity)
    (ht L M hL hle hM) a x

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
