module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Countably many charge comparisons on an unbounded set of orders.
Both the order set and the patch may depend on the endpoint law.
All underlying states still come from the heated path. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable Sparse)
open scoped Topology

def SampleTests (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (P : FieldLaw 2) : Prop :=
  ∀ Y ∈ Infrared.cluster P (profile P), (∃ d, Scales Y d) →
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
    ∀ k : ℕ, ∃ m ≥ k, ∀ X ∈ sampleConfig V m, ∀ j : ℕ,
      RowTest T q u hu P (profile P) Y (favorable X (1 / (j + 1 : ℝ)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {η c C : ℝ}

theorem RatioTests.sample {hu : ∀ i, 0 < u i} (h : RatioTests T q u hu P) :
    SampleTests T q u hu P := by
  intro Y hY hs
  obtain ⟨V, ho, hn, hz, _, ht⟩ := h Y hY hs
  refine ⟨V, ho, hn, hz, fun k => ⟨max k 2, le_max_left .., ?_⟩⟩
  intro X hx j
  exact ht _ (le_max_right ..) X (sampleConfig_subset _ _ hx).1
    (sampleConfig_subset _ _ hx).2 _ (by positivity)

theorem SampleTests.sparse (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hi : SampleTests T q u h.pos P)
    {Y : FieldLaw 2} {Δ : ℝ} (hY : Y ∈ Infrared.cluster P (profile P)) (hd : Scales Y Δ) :
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
      Sparse S Y V := by
  obtain ⟨U, hopen, hn, h₀, he⟩ := hi Y hY ⟨_, hd⟩
  obtain ⟨_, _, _, hr⟩ := ho.cluster_subset hS h hT hq hz hl hg hc hY
  refine ⟨U, hopen, hn, h₀, fun k => ?_⟩
  obtain ⟨m, hm, hw⟩ := he k
  refine ⟨m, hm, ?_⟩
  intro X hx hy ε hε
  refine ⟨_, _, _, hr, (hr.favorable_of_sample hS hd h₀ ?_ hx hy ε hε).frequently⟩
  exact fun Z hZ j => (hw Z hZ j).realization hS h hT hq hz hl ho hg hc

/-- Transfer an eventual test on every realizing sequence to both
nested limits along any prescribed magnification sequence. -/
theorem Orbit.eventual_rows (ho : Orbit P (profile P) η)
    (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P))
    (hg : Growth η c C) (hc : 0 < c)
    {Y : FieldLaw 2} {A : ℝ → Spacing → Prop}
    (ha : ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z Y →
      ∀ᶠ i in atTop, A (b i) (a i))
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (ht : Tendsto s atTop atTop)
    (hy : Tendsto (Infrared.zoom P (profile P) ∘ s) atTop (𝓝 Y)) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      A (coupling T q u j) (zoomMesh _ (hs i) (reciprocal _ (h.pos j))) := by
  by_contra hbad
  have hw : RowTest T q u h.pos P (profile P) Y (fun β a => ¬ A β a) :=
    ⟨s, hs, ht, hy, (not_eventually.mp hbad).mono fun _ hi => not_eventually.mp hi⟩
  obtain ⟨b, a, z, hr, hf⟩ := hw.realization hS h hT hq hz hl ho hg hc
  exact (not_eventually.mpr hf) (ha b a z hr)

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ} {m n : ℕ}

private theorem component_eq (h : Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2) {X : Config 2 n} (hi : Function.Injective X) :
    componentKernel P n l X = (Real.sqrt 2)^n * Equator.Magnetic.kernel P n l X := by
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := X))
  refine tendsto_nhds_unique_of_eventuallyEq (h.moving_component hS l hi hv)
    ((h.moving hS l hi hv).const_mul _) ?_
  filter_upwards with j
  rw [mul_pow, mul_assoc]

open Reheat.Reconstruction (inverted pairProduct pairProduct_inverted quotient_limit)
open UniqueCFT.Kelvin (positions)
open FirstZero.Ball (Away)

private theorem value_inverted (h : Realization S b a z P) (hS : IsRawField S)
    (hf : Conformal (componentKernel P) Δ) {X : Config 2 (m + m)}
    (hi : Function.Injective X) (hx : Away X) :
    Reconstruction.value P (positions X) = FirstZero.Ball.weight Δ X * Reconstruction.value P X := by
  rw [Reconstruction.value, Reconstruction.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : componentKernel P _ l (positions X) =
      FirstZero.Ball.weight Δ X * componentKernel P _ l X := (hf _ l X hi).2 hx
  rw [component_eq h hS l (inverted hi), component_eq h hS l hi, mul_left_comm] at he
  rw [mul_left_cancel₀ (pow_pos (Real.sqrt_pos.mpr zero_lt_two) _).ne' he, mul_left_comm]

theorem Realization.favorable_of_conformal (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hf : Conformal (componentKernel P) Δ)
    {X : Config 2 (m + m)} (hi : Function.Injective X) (hx : Away X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, favorable X ε (b j) (a j) := by
  have hw : 0 < FirstZero.Ball.weight Δ X :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (Collision.radius_pos (hx i)) _
  have hv := quotient_limit h hS hs (inverted hi)
  rw [value_inverted h hS hf hi hx, pairProduct_inverted Δ hx,
    mul_div_mul_left _ _ hw.ne'] at hv
  have hlt := (quotient_limit h hS hs hi).eventually_lt (hv.add_const ε)
    (lt_add_of_pos_right _ hε)
  exact hlt.mono fun _ h' => h'.le

/-- Conformal endpoints give the reverse implication. Along every
chosen sequence of radii the actual lattice test is eventually true
in both indices. -/
theorem RatioTests.of_conformal (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T Thermal.m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hf : ∀ Y ∈ Infrared.cluster P (profile P), ∀ Δ, Scales Y Δ →
      Conformal (componentKernel Y) Δ) : RatioTests T q u h.pos P := by
  rintro Y hY ⟨d, hd⟩
  obtain ⟨t, ht, hy⟩ := ho.realize hY
  let V := ({0} : Set (Point 2))ᶜ
  have hn : V.Nonempty :=
    ⟨Pi.single 0 1, fun he => by simpa using congrFun (show (Pi.single 0 1 : Point 2) = 0 from he) 0⟩
  have hv : Set.MapsTo UniqueCFT.Kelvin.inv V V :=
    fun _ hx h' => hx (UniqueCFT.Kelvin.inv_eq_zero.mp h')
  refine ⟨V, isClosed_singleton.isOpen_compl, hn, by simp [V], hv, ?_⟩
  intro k _ X hi hx ε hε
  have he := ho.eventual_rows hS h hT hq hz hl hg hc (Y := Y) (A := favorable X ε)
    (fun _ _ _ hr => hr.favorable_of_conformal hS hd (hf Y hY d hd) hi hx ε hε)
    (s := Real.exp ∘ t) (fun _ => Real.exp_pos _) (Real.tendsto_exp_atTop.comp ht) hy.1
  exact ⟨Real.exp ∘ t, fun _ => Real.exp_pos _, Real.tendsto_exp_atTop.comp ht, hy.1,
    (he.mono fun _ h' => h'.frequently).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
