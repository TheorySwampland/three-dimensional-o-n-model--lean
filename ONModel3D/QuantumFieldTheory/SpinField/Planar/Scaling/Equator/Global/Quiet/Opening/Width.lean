module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening
import Mathlib.Tactic.NormNum

/-! One positive width fraction controls all narrower slits by the
conditional information chain rule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set Filter MeasureTheory StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (entropy)
open NonGaussian (betaChi)
open Price (slit Shape)
open Arm.Slot (charge chain charge_nonneg)

variable {S : Finset Sweep.Site → ℝ} {X B W W' : Set ℂ}

private theorem charge_mono (hs : Submodular S) (hX : Sweep.Window X) (hB : Sweep.Window B)
    (hW : Sweep.Window W) (hW' : Sweep.Window W') (hd : Disjoint X B)
    (h : W ⊆ W') (hB' : W' ⊆ B) :
    charge S X (B \ W) W ≤ charge S X (B \ W') W' := by
  have he : (B \ W') ∪ (W' \ W) = B \ W := by
    ext z
    constructor
    · rintro (hz|hz)
      · exact ⟨hz.1,fun hz' => hz.2 (h hz')⟩
      exact ⟨hB' hz.1,hz.2⟩
    intro hz
    by_cases hz' : z ∈ W'
    · exact .inr ⟨hz',hz.2⟩
    exact .inl ⟨hz.1,hz'⟩
  have hchain := chain S hX (hB.sdiff hW') (hW'.sdiff hW) hW
  rw [sdiff_union_of_subset h,he] at hchain
  rw [hchain]
  exact le_add_of_nonneg_left (charge_nonneg hs hX (hW'.sdiff hW)
    (hd.mono_right (sdiff_subset.trans hB')))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {d ε : ℝ}

theorem width (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d) (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop, ∀ {R : ℝ} {b : Prop} {A B T : Set ℂ},
      Shape R r d b A B T → ∀ {v : ℝ}, v ≤ w*r →
        charge (entropy ν) (A ∪ T) (B \ slit B v) (slit B v) ≤ ε := by
  obtain ⟨e,he,he₀⟩ := ((cost hν hd hε).and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0 from self_mem_nhdsWithin)).exists
  refine ⟨4*e,mul_pos (by norm_num) he₀,?_⟩
  filter_upwards [he] with r hr R b A B T g v hv
  have hv' : v ≤ e*(4*r) := by simpa only [mul_comm (4:ℝ) e,mul_assoc] using hv
  have hsub : slit B v ⊆ slit B (e*(4*r)) := fun _ hz => ⟨hz.1,hz.2.trans_le hv'⟩
  exact (charge_mono (Plane.strip hν).submod (g.first.union g.last) g.base
    (window_slit g.base v) (window_slit g.base (e*(4*r)))
    (disjoint_union_left.mpr ⟨g.left,g.right⟩) hsub inter_subset_left).trans (hr g)

theorem shift (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d) (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop, ∀ {R : ℝ} {b : Prop} {A B T : Set ℂ},
      Shape R r d b A B T → ∀ {v : ℝ}, v ≤ w*r →
        |charge (entropy ν) A B T - charge (entropy ν) A (B \ slit B v) T| ≤ ε := by
  obtain ⟨w,hw,h⟩ := width hν hd hε
  refine ⟨w,hw,?_⟩
  filter_upwards [h] with r hr R b A B T g v hv
  exact (change_le (Plane.strip hν).submod g.first g.base g.last
    (window_slit g.base v) g.left g.right inter_subset_left).trans (hr g hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
