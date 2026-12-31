module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Lane

/-! Apply the same stationary real field at each visited parameter to the symmetry and separation hypotheses of the stationary opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Reference Carrier Reflect.Readout
open Meet.Restart (Tight)
open Reflect.Window (scale)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedKernel normalizedLaw)
open scoped Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {m n : ℕ} {T : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ}

theorem sampled {I : Type*} {b : Filter I} {P : I → FieldLaw 2} {z : I → Letters A}
    {U : I → Reader A} {G : I → Source} {p : I → Table A}
    (hT : Tier.Respects β T) (hi : Meet.Mixing.Interior T)
    (hr : ∀ᶠ i in b, Realization T (U i) (G i) (p i) (P i) (z i))
    (ho : ∀ᶠ i in b, Tight (U i) ∧ Turns β (U i) ∧ Translation (G i) ∧ Cubic (G i))
    (hm : ∀ᶠ i in b, Mirrors (P i)) (hc : Decorrelation.Cuts b P)
    {u : ℕ → I} (hu : Tendsto u l b) (hw : Meet.PositiveScale l w) (n : ℕ) :
    (∀ᶠ i in l, Tier.Symmetric β (z (u i)) ∧ Reflected (z (u i)) β) ∧
    ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (z (u x.1.1)) (scale σ x) c J := by
  have he := ((hr.and ho).and hm).mono fun _ h =>
    reading h.1.1 hT hi h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2
  refine ⟨(hu.eventually he).mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  intro σ hσ c hc' J hJ L
  have ht : Tendsto (fun x => u x.1.1) (Gain.sample l w n L) b :=
    hu.comp (tendsto_comap.comp (Gain.first l w n L))
  have h := Gain.radius hw n L
  have hd : Tendsto (scale (w := w) (L := L) σ) (Gain.sample l w n L) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := h.zero.sqrt
      rw [Real.sqrt_zero] at hh
      exact hh.rpow_const_nhds_zero hσ.1
    exact h.pos.mono fun _ hx => Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hx) _
  filter_upwards [ht.eventually he,(ht.prodMk hd).eventually (hc.remote hc' hJ),
    hd.eventually self_mem_nhdsWithin,(hd.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one] with x h₁ h₂ h₃ h₄
  exact h₁.2.2 h₃ h₄ hc' hJ h₂

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
    {X : Detector A E} {h : E → H} {U : E → Reader A} {G : E → Source} {p : E → Table A}
    {k : E → Kernel 2} {δ : E → ℝ} {q : Seminorm ℝ (SpinTest 2)} {C : ℝ}

theorem stationary (F : Family T X h U G p)
    (s : Network.Flow.Spectrum Q Δ) (hQ : Base (normalizedLaw Q))
    (hT : Tier.Respects β T) (hi : Meet.Mixing.Interior T)
    (ho : ∀ᶠ i in 𝓝[{x | h x = 0}] 0, Tight (U i) ∧ Turns β (U i) ∧
      Translation (G i) ∧ Cubic (G i))
    (hs : ∀ᶠ i in 𝓝[{x | h x = 0}] 0,
      Physical Q q C (G i) (F.field i) (k i) (δ i))
    (hd : Tendsto δ (𝓝[{x | h x = 0}] 0) (𝓝 Δ))
    (hp : PointLimit (𝓝[{x | h x = 0}] 0) k (normalizedKernel Q))
    (hb : KernelBound (𝓝[{x | h x = 0}] 0) k)
    (ha : Heights (𝓝[{x | h x = 0}] 0) k δ Q Δ)
    {u : ℕ → E} (hu : Tendsto u l (𝓝 0)) (hz : ∀ᶠ i in l, h (u i) = 0)
    (hw : Meet.PositiveScale l w) (n : ℕ) :
    (∀ᶠ i in l, Tier.Symmetric β (F.letter (u i)) ∧ Reflected (F.letter (u i)) β) ∧
    ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ x in Gain.sample l w n L, Separated (F.letter (u x.1.1)) (scale σ x) c J := by
  let b := 𝓝[{x | h x = 0}] (0:E)
  have : b.NeBot := nhdsWithin_neBot_of_mem F.center
  have hx : Tendsto u l b := tendsto_nhdsWithin_iff.mpr ⟨hu,hz⟩
  have hr : ∀ᶠ i in b, Realization T (U i) (G i) (p i) (F.field i) (F.letter i) := by
    filter_upwards [self_mem_nhdsWithin,
      (Metric.closedBall_mem_nhds (0:E) F.positive : Metric.closedBall _ _ ∈ 𝓝 (0:E))
        |> mem_nhdsWithin_of_mem_nhds] with i hi' hi''
    exact F.realizes i (by simpa using hi'') hi'
  obtain ⟨hm,hc⟩ := physical s hQ (hr.mono fun _ hi' => hi'.magnetic) hs hd hp hb ha
  exact sampled hT hi hr ho hm hc hx hw n

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
