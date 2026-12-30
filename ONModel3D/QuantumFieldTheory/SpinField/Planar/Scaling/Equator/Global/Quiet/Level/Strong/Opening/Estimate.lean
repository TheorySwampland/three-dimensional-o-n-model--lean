module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Select
import Mathlib.Tactic.Linarith

/-! The two-end estimate is stable under one-sided limits from
regular cuts. Endpoint bounds need hold only along a sequence avoiding
an arbitrary countable set of displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open Loop.Time Filter MeasureTheory
open scoped Topology

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}
    {ι : Type*} [Fintype ι] {E L : ℝ≥0∞}

local notation "𝓜" => planeNet G.net

theorem lower (c : Chart 𝓜 d φ K b)
    (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ho : IsOpen A) (ha : ∀ z ∈ A, d z ≤ 0 ∧ 120*b < φ z)
    (hb : ∀ z ∈ B, d z ≤ 0 ∧ φ z < -(120*b))
    (hl : L < chargeAt x (𝓜 (inset d 0)) (join (𝓜 (inset d 0)) (𝓜 A)) (𝓜 B)) :
    ∃ C : Set ℝ, C.Countable ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∉ C → ∀ F Y : ι → Set ℂ,
      Endpoints 𝓜 d φ b s F Y → L < ENNReal.ofReal (3*ε) + endpointSum x 𝓜 d φ b s F Y := by
  have hd : Disjoint (inset d 0 ∪ A) B := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hz with h|h
    · exact (show 0 < d z from h).not_ge (hb z hz').1
    linarith only [c.pos,(ha z h).2,(hb z hz').2]
  obtain ⟨C,hC,hr⟩ := c.read (ι := ι) q v g he hc hε ha hb
  refine ⟨C,hC,?_⟩
  filter_upwards [inset_strict ⟨q.planar,q.circles⟩ c.depth.continuous ho v.unit hd hl,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c.pos)] with s hs hp hu hn F Y h
  exact hs.trans_le (hr s ⟨hp,hu⟩ hn F Y h)

theorem estimate (c : Chart 𝓜 d φ K b)
    (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ho : IsOpen A) (ha : ∀ z ∈ A, d z ≤ 0 ∧ 120*b < φ z)
    (hb : ∀ z ∈ B, d z ≤ 0 ∧ φ z < -(120*b))
    (hcost : ∀ L : ℝ≥0∞, E < L → ∀ C : Set ℝ, C.Countable →
      ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∉ C ∧ ∃ F Y : ι → Set ℂ, Endpoints 𝓜 d φ b s F Y ∧
        endpointSum x 𝓜 d φ b s F Y ≤ L) :
    chargeAt x (𝓜 (inset d 0)) (join (𝓜 (inset d 0)) (𝓜 A)) (𝓜 B) ≤
      ENNReal.ofReal (3*ε) + E := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin => le_of_not_gt fun hl => ?_
  rw [add_assoc] at hl
  obtain ⟨C,hC,h⟩ := lower (ι := ι) c q v g he hc hε ho ha hb hl
  have hE : E ≠ ⊤ := ((le_add_of_nonneg_left bot_le).trans_lt hfin).ne
  have h' : E < E + δ := ENNReal.lt_add_right hE (by exact_mod_cast hδ.ne')
  obtain ⟨s,⟨hn,F,Y,hp,hu⟩,hs⟩ := ((hcost _ h' C hC).and_eventually h).exists
  exact (hs hn F Y hp).not_ge (add_le_add le_rfl hu)

theorem estimate_uniform (c : Chart 𝓜 d φ K b)
    (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ho : IsOpen A) (ha : ∀ z ∈ A, d z ≤ 0 ∧ 120*b < φ z)
    (hb : ∀ z ∈ B, d z ≤ 0 ∧ φ z < -(120*b))
    (hcost : ∀ s ∈ Ioo 0 b, ∃ F Y : ι → Set ℂ, Endpoints 𝓜 d φ b s F Y ∧
      endpointSum x 𝓜 d φ b s F Y ≤ E) :
    chargeAt x (𝓜 (inset d 0)) (join (𝓜 (inset d 0)) (𝓜 A)) (𝓜 B) ≤
      ENNReal.ofReal (3*ε) + E := by
  refine estimate (ι := ι) c q v g he hc hε ho ha hb fun L hl C hC => frequently_iff.mpr ?_
  intro U hU
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  have hpos : 0 < min u b := lt_min hu c.pos
  have hex : ∃ s ∈ Ioo 0 (min u b), s ∉ C := by
    by_contra h
    have h₀ := (hC.mono (show Ioo 0 (min u b) ⊆ C from
      fun s h' => by_contra fun hn => h ⟨s,h',hn⟩)).measure_zero volume
    rw [Real.volume_Ioo] at h₀
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpos)).ne' h₀
  obtain ⟨s,⟨hs',hm⟩,hn⟩ := hex
  obtain ⟨hu',hb'⟩ := lt_min_iff.mp hm
  obtain ⟨F,Y,hp,hc'⟩ := hcost s ⟨hs',hb'⟩
  exact ⟨s,hs ⟨hs',hu'⟩,hn,F,Y,hp,hc'.trans hl.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
