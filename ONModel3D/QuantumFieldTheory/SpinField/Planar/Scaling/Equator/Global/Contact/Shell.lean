module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Shell.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Frame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the two halves in order. Near the lower endpoint the part
read in the first step lies outside the local frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Shell

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {M α C p₀ r d v : ℝ}

theorem estimate (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hl : Local S α p₀ C)
    (hr : 0 < r) (hv : 0 < v) (hd : 0 < d) (hu : d ≤ 24/25)
    (hm : min v d ≤ 1/10000000) (hp : 2560*min v d ≤ p₀) (w : ℝ) :
    charge S (band r v d (d*ratio)) (D r ∪ right r v d) (front r w) ≤
      (2*C*2560^α)*(min v d)^α := by
  let X := band r v d (d*ratio)
  let U := X ∩ {z : ℂ | 0 < z.im}
  have hx : Sweep.Window X := window_band ..
  have hn : Sweep.Window U :=
    ⟨hx.measurable.inter (measurableSet_lt measurable_const Complex.measurable_im),
      hx.bounded.subset inter_subset_left⟩
  have hb := (window_D r).union (window_right r v d)
  have hy := window_front r w
  have hf₀ := Graph.frame hr hv.le hd hu hm
  have hq : 2560*min v d ∈ Ioc (0:ℝ) p₀ :=
    ⟨mul_pos (by norm_num) (lt_min hv hd),hp⟩
  have ha : U ⊆ X := inter_subset_left
  have hsep := Slice.apart r v d (d*ratio)
  have haway := Slice.far r v d (d*ratio) w
  have hh := chain_left S hn (hx.sdiff hn) hb hy
  rw [union_sdiff_cancel ha] at hh
  rw [hh]
  have eq : (2*C*2560^α)*(min v d)^α =
      C*(2560*min v d)^α + C*(2560*min v d)^α := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2560) (le_min hv.le hd.le)]
    ring
  rw [eq]
  apply add_le_add
  · refine local_bound hs.submod he hl hq hf₀ (Graph.measurable_patch ..)
      (Rim.Move.pull_rigid hs.translate Rim.Move.rigid_id)
      hn hb hy (hsep.mono_right ha) (haway.mono_left ha) ?_ ?_ ?_
    · intro z hz
      have hy : 0 < z.im := hz.2
      simpa only [id_eq,abs_of_pos hy] using thin hr hv hd hu hz.1
    · intro z hz
      obtain ⟨h₁,h₂⟩ := zone_pos hr hd hu hz
      simpa only [id_eq,abs_of_pos h₂] using Slice.cut (d := d) hr hv.le h₁.le
    intro z hz h
    exact (zone_pos hr hd hu hz).1.not_gt (Slice.front_neg h)
  have hm : Pull S (fun z : ℂ => conj z) :=
    Rim.Move.pull_mirror hs.translate hf ⟨0,1,fun z => by simp⟩
  refine local_bound hs.submod he hl hq hf₀ (Graph.measurable_patch ..)
    hm (hx.sdiff hn) (hb.union hn) hy
    (disjoint_union_left.mpr ⟨hsep.mono_right sdiff_subset,
      disjoint_left.mpr fun _ h ht => ht.2 h⟩)
    (haway.mono_left sdiff_subset) ?_ ?_ ?_
  · intro z hz
    have hy : (conj z).im ≤ 0 := le_of_not_gt fun h => hz.2 ⟨hz.1,h⟩
    have hh' := thin hr hv hd hu hz.1
    rw [abs_of_nonpos hy,Complex.conj_im,neg_neg,Complex.conj_re] at hh'
    exact hh'
  · intro z hz
    obtain ⟨h₁,h₂⟩ := zone_pos hr hd hu hz
    have hn' : conj z ∉ U := fun h => (neg_neg_of_pos h₂).not_gt h.2
    rw [mem_union,or_iff_left hn',Slice.cut hr hv.le (show 0 ≤ (conj z).re from h₁.le),
      Complex.conj_re,Complex.conj_im,abs_neg,abs_of_pos h₂]
  intro z hz h
  exact (zone_pos hr hd hu hz).1.not_gt (Slice.front_neg (z := conj z) h)

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
