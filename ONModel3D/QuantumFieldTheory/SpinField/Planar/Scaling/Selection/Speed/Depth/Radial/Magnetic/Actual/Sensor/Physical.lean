module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual detector rows converge at every fixed pair of delays
and obey a uniform exponential bound. The stationary operator series
is absolutely summable in both its site and its low delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert project positive)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Predict (stationary reading)
open scoped Classical RealInnerProductSpace Topology
open NonGaussian Real
open Chain.Scale.Report.Gain.Carrier (canon Decays)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows)
open Chain.Scale.Report.Gain.Interior (Interval)

structure Bounds (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ)
    (L₀ k m : ℕ) (ω d C : ℝ) : Prop where
  finite : ∃ δ ≥ η, Estimate ν δ L₀ k m ω d C
  predict : ∃ δ ≥ η, Predict.Uniform ν δ
  space : ∃ δ ≥ η, ∃ B ≥ (0:ℝ), ∃ c > (0:ℝ), Predict.Screened ν δ B c

theorem bounds {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ ω > (0:ℝ), ∀ m : ℕ, ∀ d > (0:ℝ),
      ∃ C > (0:ℝ), Bounds ν η L₀ k m ω d C := by
  obtain ⟨η₀,h₀,L₀,h⟩ := estimate hν
  obtain ⟨η₁,h₁,ht⟩ := Predict.uniform hν
  obtain ⟨η₂,h₂,B,hB,c,hc,hs⟩ := Predict.screened hν
  refine ⟨min η₀ (min η₁ η₂),lt_min h₀ (lt_min h₁ h₂),L₀,fun k hk => ?_⟩
  obtain ⟨ω,hω,h⟩ := h k hk
  refine ⟨ω,hω,fun m d hd => ?_⟩
  obtain ⟨C,hC,h⟩ := h m d hd
  exact ⟨C,hC,⟨η₀,min_le_left _ _,h⟩,
    ⟨η₁,(min_le_right _ _).trans (min_le_left _ _),ht⟩,
    ⟨η₂,(min_le_right _ _).trans (min_le_right _ _),B,hB.le,c,hc,hs⟩⟩

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N m : ℕ} {K : Channel (width m) A} {p : Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hk : K.push p = p) (hh : Homogeneous p) (D : Detector A X) (hN : D.sites ⊆ box N)
    [CompleteSpace X] {I : Type} [Fintype I]
    {σ : Type*} {l : Filter σ} [l.NeBot] {W R S : σ → ℕ} {Q : σ → ℕ → Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ω d C B u ε κ : ℝ} {k L₀ : ℕ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hl : ∀ t i, Lower (Q t i) κ)
    (hs : ∀ t, N ≤ S t)
    (V : ∀ t, ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (Q t j))
    (L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p)

theorem Bounds.kernel (h : Bounds ν η L₀ k m ω d C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : (0:Site) ∉ K.cell) (hm : 0 < m) (hε : ε ≤ η) (hu' : 0 < u)
    (hd : 0 < d) (h₂ : 2 ≤ k) (hp : Lower p κ)
    (hW : Tendsto W l atTop) (hR : Tendsto R l atTop)
    (hn : ∀ᶠ t in l, R t ≤ W t ∧ R t+2*N+4 ≤ S t)
    (hP : ∀ᶠ t in l, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
      Interval ν hc κ ε L₀ (R t) b a δ p (fun i => Q t (W t+i)))
    (hQ : ∀ t j, Homogeneous (Q t j))
    (hL : ∀ᶠ t in l, ∀ j ≤ 2*W t, ∀ i < j, ∀ x : I, Decays (Q t j) (2*k) d
      (B * exp (-(u*((j:ℝ)-i)))) (canon (positive (hl t j) hκ) (V t i j (Pi.single x 1))))
    (hw : ∀ j, Words l (fun t => Q t (W t+j)) p)
    (hv : ∀ j k x, Follows l (fun t => Q t (W t+j)) p
      (fun t => V t (W t+j-1-k) (W t+j) (Pi.single x 1)) (L k (Pi.single x 1))) :
    Kernel l W (fun t => row hc hκ (hl t) (hs t) D hN (W t) (R t) (V t))
      (panel hk hh D hN L) (min ω u) (factor D hN I C B) ∧ Absolute hk hh D hN L := by
  obtain ⟨_,h₀,he⟩ := h.finite
  obtain ⟨_,h₁,hp'⟩ := h.predict
  obtain ⟨_,h₃,M,hM,c,hc',hsc⟩ := h.space
  have ha : Predict.Along l ν hc κ ε (fun t i => Q t (W t+i)) := by
    intro j
    filter_upwards [hP,hR.eventually_gt_atTop j] with t ht hj
    obtain ⟨p,b,a,δ,hI⟩ := ht
    exact ⟨L₀,R t,b,a,δ,p,hj,hI⟩
  have ht : Tendsto S l atTop := tendsto_atTop_mono' l
    (hn.mono fun t ht => show R t ≤ S t by have := ht.2; omega) hR
  have hb (j r : ℕ) (i : I) : ∀ᶠ t in l, Decays (Q t (W t+j)) (2*k) d
      (B * exp (-(u*((r:ℝ)+1)))) (canon (positive (hl t (W t+j)) hκ)
        (V t (W t+j-1-r) (W t+j) (Pi.single i 1))) := by
    filter_upwards [hL,hW.eventually_gt_atTop (j+r)] with t hL hW
    have h₄ := hL (W t+j) (by omega) (W t+j-1-r) (by omega) i
    have h₅ : ((W t+j:ℕ):ℝ) - (W t+j-1-r:ℕ) = r+1 := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show W t+j = r+1+(W t+j-1-r) by omega)
    rwa [h₅] at h₄
  have hr (j r : ℕ) (i : I) (x : Word A N) :=
    hsc.read (q := fun t a => Q t (W t+a)) hc hκ hp (point x)
      (fun t a => hl t (W t+a)) (fun t => hQ t (W t+j)) hh hs hM hc' hp'
      (hε.trans h₃) (hε.trans h₁) hk
      (fun y => by unfold point; split <;> norm_num) ht hw ha hd
      (mul_nonneg hB (Real.exp_pos _).le) (by omega) (hb j r i) (hv j r i)
  have henv : Envelope hk hh N L := fun j =>
    ⟨_,_,exp_sum hu' B,Predict.price_sum hc' hd M N j m,fun _ => by positivity,
      fun _ => Predict.price_nonneg hM,fun r i x => (hr j r i x).2⟩
  refine ⟨he.kernel D hN hc hκ hl hs V hC hB hu hm (hε.trans h₀) hu'.le hW hR hn hP
    (.of_forall fun t j _ => hQ t (W t+j)) hL ?_,henv.absolute D hN⟩
  intro j r i
  rw [henv.single D hN]
  simp only [vector,LinearMap.sum_apply,LinearMap.smulRight_apply]
  exact tendsto_finsetSum _ fun x _ => (hr j r i x).1.smul tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
