module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Inversion from ratios of unnormalized lattice observables. Each
test uses one temperature and one mesh for both configurations and
for every pair in their denominators. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable RatioTest)
open scoped Topology

/-- Favorable observations on one inversion-invariant open patch per
endpoint. The test uses no prior value of its scaling dimension. -/
def RatioTests (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (P : FieldLaw 2) : Prop :=
  ∀ Y ∈ Infrared.cluster P (profile P), (∃ d, Scales Y d) →
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧ Set.MapsTo UniqueCFT.Kelvin.inv V V ∧
    ∀ n : ℕ, 2 ≤ n → ∀ X : Config 2 (n+n), Function.Injective X →
      (∀ i, X i ∈ V) → ∀ ε > (0 : ℝ), RowTest T q u hu P (profile P) Y (favorable X ε)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {η c C : ℝ} {V : Set (Point 2)}

theorem RatioTests.channelTests (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hi : RatioTests T q u h.pos P)
    (hr : ResolutionTests S (h.lattice hS) P η) :
    ChannelTests (h.lattice hS) P η := by
  have hm := ho.cluster_subset hS h hT hq hz hl hg hc
  apply hr.channelTests hS ho hm
  intro Y hY hd
  obtain ⟨U, hopen, hn, h₀, hv, he⟩ := hi Y hY ⟨_, hd⟩
  obtain ⟨_, _, _, hreal⟩ := hm hY
  refine hreal.conformal_of_ratios hS hd hopen hn h₀ hv ?_
  intro n hh X hx hy ε hε
  exact (he n hh X hx hy ε hε).realization hS h hT hq hz hl ho hg hc

/-- A test for every sufficiently fine mesh in a short length window
automatically works on each normalized thermal realization. -/
def WindowRatios (V : Set (Point 2)) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X : Config 2 (n+n), Function.Injective X →
    (∀ i, X i ∈ V) → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ a : Spacing in atBot,
      ∀ β ∈ Set.Icc (betaChi/2) betaChi, a.val⁻¹ * m β ≤ δ → favorable X ε β a

theorem WindowRatios.ratioTest (h : WindowRatios V) (hY : Y ∈ family S) : RatioTest S Y V := by
  obtain ⟨b, a, z, hr⟩ := hY
  intro n hn X hi hx ε hε
  obtain ⟨δ, hδ, hd⟩ := h n hn X hi hx ε hε
  refine ⟨b, a, z, hr, Eventually.frequently ?_⟩
  filter_upwards [(NonGaussian.Ratio.tendsto_atBot_of_vanishing hr.fine).eventually hd,
    hr.mass.eventually_le_const hδ] with i ht hm
  exact ht _ (b i).property hm

theorem WindowRatios.ratios (hr : WindowRatios V) (hopen : IsOpen V) (hn : V.Nonempty)
    (h₀ : 0 ∉ V) (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (hu : Tendsto u atTop atTop)
    (hp : ∀ i, 0 < u i) (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) : RatioTests T q u hp P := by
  intro Y hY _
  obtain ⟨t, ht, hl⟩ := ho.realize hY
  refine ⟨V, hopen, hn, h₀, hv, ?_⟩
  intro n hh X hx hy ε hε
  obtain ⟨δ, hδ, hd⟩ := hr n hh X hx hy ε hε
  refine ⟨Real.exp ∘ t, fun i => Real.exp_pos _, Real.tendsto_exp_atTop.comp ht, hl.1, ?_⟩
  refine Eventually.frequently (Eventually.of_forall fun i => Eventually.frequently ?_)
  have hm := hz.const_mul (Real.exp (t i))
  rw [mul_zero] at hm
  have ha' : Vanishing (fun j => reciprocal (u j) (hp j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  have ha := zoomMesh_vanishing ha' (Real.exp_pos (t i))
  filter_upwards [(NonGaussian.Ratio.tendsto_atBot_of_vanishing ha).eventually hd,
    eventually_band hT hq hu, hm.eventually_le_const hδ] with j hj hb hle
  exact hj _ hb (by simpa only [zoomMesh, Dilation.mesh, reciprocal, rate, coupling,
    mul_inv, inv_inv, mul_assoc] using! hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
