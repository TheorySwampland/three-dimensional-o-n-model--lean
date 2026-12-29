module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Radius
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered

/-! At all but countably many interior ratios, the ring reading can
be bracketed by nearby ratios on either side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {κ : ℝ}

theorem ring_exceptional (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : Isolated.ExteriorFinite Ω M) :
    {κ | κ ∈ Ioo (1:ℝ) 2 ∧ ¬ ContinuousAt (ring Ω M) κ}.Countable := by
  refine (ring_mono hΩ hm hf).countable_not_continuousWithinAt.mono ?_
  rintro κ ⟨hκ,hn⟩
  exact ⟨hκ,fun h => hn (h.continuousAt (Ioo_mem_nhds hκ.1 hκ.2))⟩

theorem ring_neighbors (hκ : κ ∈ Ioo (1:ℝ) 2) (hc : ContinuousAt (ring Ω M) κ)
    {a b : ℝ} (ha : a < ring Ω M κ) (hb : ring Ω M κ < b) :
    ∃ s ∈ Ioo (1:ℝ) 2, ∃ t ∈ Ioo (1:ℝ) 2,
      s < κ ∧ κ < t ∧ a < ring Ω M s ∧ ring Ω M t < b := by
  have hl : ∀ᶠ x in 𝓝[<] κ, a < ring Ω M x :=
    (hc.eventually_mem (Ioi_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ x in 𝓝[>] κ, ring Ω M x < b :=
    (hc.eventually_mem (Iio_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  have hs' : ∀ᶠ x in 𝓝[<] κ, x ∈ Ioo 1 κ := Ioo_mem_nhdsLT hκ.1
  have ht' : ∀ᶠ x in 𝓝[>] κ, x ∈ Ioo κ 2 := Ioo_mem_nhdsGT hκ.2
  obtain ⟨s,hs,hsa⟩ := (hs'.and hl).exists
  obtain ⟨t,ht,htb⟩ := (ht'.and hu).exists
  exact ⟨s,⟨hs.1,hs.2.trans hκ.2⟩,t,⟨hκ.1.trans ht.1,ht.2⟩,hs.2,ht.1,hsa,htb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
