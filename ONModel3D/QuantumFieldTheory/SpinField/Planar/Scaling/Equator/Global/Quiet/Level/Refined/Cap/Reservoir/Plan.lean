module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single starting index and cost sequence suffice for every
normalized preparation of the fixed algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Cap.Window (Atoms Measurement read edge Plan Series ring)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {G : Ground H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {E T : Set ℂ}
    {q κ t s r b δ i o : ℝ} {c : ℂ} {N : ℕ} {d : ℕ → ℝ}

structure Schedule (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H)
    (κ t : ℝ) (E T : Set ℂ) (N : ℕ) (d : ℕ → ℝ) (r : ℝ) : Prop where
  cost : Summable (fun n => d n / min (step t n) (step t (n+1)))
  atoms : ∀ n ≥ N, Atoms M x T (step t n/8)
  rate : ∀ n ≥ N, step t n ≤ 2*step t (n+1) ∧ step t (n+1) ≤ 2*step t n ∧
    0 ≤ r*d n ∧ Rate M x Ω (envelope κ) E T (step t n) (step t (n+1)) (r*d n)

theorem Schedule.plan (h : Schedule M x Ω κ t E T N d r) :
    Plan M x Ω κ (step t) E T :=
  ⟨eventually_atTop.2 ⟨N,h.atoms⟩,fun n => r*d n,
    (h.cost.mul_left r).congr fun _ => (mul_div_assoc ..).symm,
    eventually_atTop.2 ⟨N,h.rate⟩⟩

theorem room (a : Window.Room M T B) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ z ∈ T, M (ball z (2*(step t n/8))) ≤ B := by
  have hu : Tendsto (fun n => 2*(step t n/8)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun n => mul_pos two_pos (div_pos (Dyadic.pos ht n) (by norm_num))⟩
    simpa only [zero_div,mul_zero] using
      (((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).div_const 8).const_mul 2
  exact (hu.eventually a.balls).mono fun _ hn _ hz => hn _ (subset_closure hz)

theorem Charts.schedule [TopologicalSpace.SeparableSpace H] (f : Charts M Ω U K q)
    (a : Window.Room M T B) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (he : T.Nonempty) (g : Read.Dyadic.Detects M Ω)
    (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2) (h : Select.Aligned κ t E) :
    ∃ d : ℕ → ℝ, Summable (fun n => d n / min (step t n) (step t (n+1))) ∧
      ∀ᶠ N in atTop, ∀ Y ∈ B.commutant, ‖Y Ω‖ = 1 → star Y (Y Ω) ∈ K →
        Schedule M (Y Ω) Ω κ t E T N d ‖Gap.average u v U Y‖ := by
  obtain ⟨J,hJ,hj⟩ := h
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded J
  obtain ⟨C,γ,hc,hγ,hh⟩ := f.rate a u v hb he g (J.card+36) hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  have hw := Dyadic.summable ht hγ C
  refine ⟨fun n => Dyadic.cost C γ (step t (n+1)),hw,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((hj.and (hu.eventually hh)).and (hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))).and (room a ht))
  filter_upwards [eventually_ge_atTop N] with m hm Y hy hx hz
  refine ⟨hw,fun n hn => Window.prepared g (div_pos (Dyadic.pos ht n) (by norm_num))
    (fun _ h => anti ((hN n (hm.trans hn)).2 _ h) hy) hx,fun n hn => ?_⟩
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩ := hN n (hm.trans hn)
  have hs := Dyadic.pos ht (n+1)
  have hi : step t n = 2*step t (n+1) := by rw [Dyadic.half]; ring
  rw [hi]
  refine ⟨le_rfl,by linarith only [hs],by unfold Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut => h₂ _ hy hx hz _ _ _ (Dyadic.small hJ hk h₁ hs (le_of_lt h₃) hR hr hcut)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir
end
