module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prepared vector only needs decay for windows meeting the
fixed closed belt. The spacing witness is the one already chosen
for the original disk. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (Small step cost)
open Refined.Section (charge)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {E T : Set ℂ} {κ t : ℝ} {Y : H →L[ℂ] H}

def Decay (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (T : Set ℂ) : Prop :=
  ∀ k : ℕ, ∀ R : ℝ, 12 ≤ R → ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ U A B, Dyadic.Small k s R U A B → U ∪ A ∪ B ⊆ closure T →
      |charge M x Ω U A B| ≤ Dyadic.cost C γ s

theorem plan (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2) (h : Select.Aligned κ t E)
    (ha : ∀ᶠ n in atTop, Atoms M x T (step t n/8)) (hd : Decay M x Ω T) :
    Plan M x Ω κ (step t) E T := by
  obtain ⟨K,hK,he⟩ := h
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded K
  obtain ⟨C,γ,hc,hγ,hh⟩ := hd (K.card+36) R hR
  refine ⟨ha,fun n => Dyadic.cost C γ (step t (n+1)),Dyadic.summable ht hγ C,?_⟩
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  filter_upwards [he,hu.eventually hh,hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with n hn hf hl
  have hs := Dyadic.pos ht (n+1)
  have hi : step t n = 2*step t (n+1) := by rw [Dyadic.half]; ring
  rw [hi]
  refine ⟨le_rfl,by linarith only [hs],by unfold Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut => hf _ _ _ (Dyadic.small hK hk hn hs (le_of_lt hl) hR hr hcut)

theorem prepare (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2) (h : Select.Aligned κ t E)
    (hv : Read.Dyadic.Detects M Ω) (hy : ‖Y Ω‖ = 1)
    (hc : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ T, Y ∈ (M (ball z s)).commutant)
    (hd : Decay M (Y Ω) Ω T) : Plan M (Y Ω) Ω κ (step t) E T := by
  refine plan ht hk h ?_ hd
  have hu : Tendsto (fun n => 2*(step t n/8)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun n => mul_pos two_pos (div_pos (Dyadic.pos ht n) (by norm_num))⟩
    simpa only [zero_div,mul_zero] using
      (((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).div_const 8).const_mul 2
  exact (hu.eventually hc).mono fun n hn => prepared hv (div_pos (Dyadic.pos ht n) (by norm_num)) hn hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
