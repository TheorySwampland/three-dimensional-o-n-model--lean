module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential agreement on two discrete heat intervals implies agreement up to the common time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

variable {ι : Type*} {V : Filter ι} {r : ι → ℝ} {F G : ι → ℂ → ℂ}
    {U D E K : Set ℂ} {c : ℂ} {a b : ℝ}
variable {H L s u d B : ℝ}

theorem core_connected (a b H : ℝ) : IsPreconnected (core a b H) := by
  let f (p : ℝ × ℝ) : ℂ := (p.1:ℂ) + p.2 * Complex.I
  have he : core a b H = f '' (Ioo a b ×ˢ Ioo (-H) H) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re,z.im),⟨⟨hz.1,hz.2.1⟩,abs_lt.mp hz.2.2⟩,Complex.re_add_im z⟩
    rintro ⟨⟨x,y⟩,⟨⟨h₁,h₂⟩,hm⟩,rfl⟩
    simpa [core,f] using And.intro h₁ (And.intro h₂ (abs_lt.mpr hm))
  rw [he]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f
    (show Continuous f by unfold f; fun_prop).continuousOn

theorem double_exp (hr : Tendsto r V atTop) (hab : a < b) :
    ∀ᶠ i in V, 2 * exp (a*r i) ≤ exp (b*r i) := by
  filter_upwards [(hr.const_mul_atTop (sub_pos.mpr hab)).eventually_ge_atTop 1] with i hi
  have h := exp_one_gt_two.le.trans (exp_le_exp.mpr hi)
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

theorem Slow.sub_bound (hr : Tendsto r V atTop) (hs : Slow V r F U)
    (hg : ∀ᶠ i in V, ∀ z ∈ U, ‖G i z‖ ≤ B) :
    Slow V r (fun i z => F i z - G i z) U := by
  intro ε he
  have ht := tendsto_exp_atTop.comp (hr.const_mul_atTop (half_pos he))
  filter_upwards [hs _ (half_pos he),hg,ht.eventually_ge_atTop B,
    double_exp hr (half_lt_self he)] with i hi hj hb hd z hz
  have h := (hj z hz).trans hb
  exact (norm_sub_le _ _).trans ((add_le_add (hi z hz) h).trans ((two_mul _).symm.le.trans hd))

theorem Grid.edge (hr : Tendsto r V atTop) (hd : 0 < d) (hda : d < a)
    (hL : 0 < L) (hH : L < H)
    (hf : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (box 0 a H))
    (hs : Slow V r F (box 0 a H))
    (hg : ∀ᶠ i in V, DifferentiableOn ℂ (G i) (box 0 a H) ∧
      ∀ z ∈ box 0 a H, ‖G i z‖ ≤ B)
    (h : Grid V r (fun i z => F i z - G i z) a) :
    Fast V r (fun i z => F i z - G i z) (box d d L) := by
  have hsub := core_subset 0 a H
  have hslow := hs.sub_bound hr (hg.mono fun _ h => h.2)
  have hhol : ∀ᶠ i in V, DifferentiableOn ℂ (fun z => F i z - G i z) (core 0 a H) :=
    (hf.and hg).mono fun _ h => (h.1.sub h.2.1).mono hsub
  have h₀ : (d:ℂ) ∈ core 0 a H := ⟨hd,hda,by simpa using hL.trans hH⟩
  exact h.fast hr (core_open _ _ _) (core_connected _ _ _) (hslow.mono hsub)
    hhol hd hda h₀ (box_compact _ _ _) (fun _ hz =>
      ⟨hd.trans_le hz.1,hz.2.1.trans_lt hda,hz.2.2.trans_lt hH⟩)

theorem passage_of_grid (hr : Tendsto r V atTop) (ha : 0 < a) (has : a ≤ s)
    (hu : |u| < H) (hB : 1 ≤ B) {J : ι → ℂ → ℂ}
    (hf : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (box (-a) a H))
    (hs : Slow V r F (box (-a) a H))
    (hg : ∀ᶠ i in V, DifferentiableOn ℂ (G i) (box 0 a H) ∧
      ∀ z ∈ box 0 a H, ‖G i z‖ ≤ B)
    (hj : ∀ᶠ i in V, DifferentiableOn ℂ (J i) (box 0 a H) ∧
      ∀ z ∈ box 0 a H, ‖J i z‖ ≤ B)
    (hp : Grid V r (fun i z => F i z - G i z) a)
    (hm : Grid V r (fun i z => F i (-z) - J i z) a) :
    Passage V s u G J := by
  let d := min (a/2) ((H-|u|)/8)
  let L := (H+|u|)/2
  have hd : 0 < d := lt_min (half_pos ha) (by linarith)
  have hda : d < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hL : 0 < L := by unfold L; linarith [abs_nonneg u]
  have hH : L < H := by unfold L; linarith
  have hu' : |u| + 3*d ≤ L := by
    unfold L
    linarith only [show d ≤ (H-|u|)/8 from min_le_right _ _,hu]
  have hsub : box (-d) d L ⊆ box (-a) a H :=
    fun _ hz => ⟨(neg_le_neg hda.le).trans hz.1,hz.2.1.trans hda.le,hz.2.2.trans hH.le⟩
  have h₀ : box 0 d L ⊆ box 0 a H :=
    fun _ hz => ⟨hz.1,hz.2.1.trans hda.le,hz.2.2.trans hH.le⟩
  have h₁ : box 0 a H ⊆ box (-a) a H :=
    fun _ hz => ⟨(neg_nonpos.mpr ha.le).trans hz.1,hz.2⟩
  have h₂ : MapsTo (fun z : ℂ => -z) (box 0 a H) (box (-a) a H) := by
    intro z hz
    exact ⟨neg_le_neg hz.2.1,(neg_nonpos.mpr hz.1).trans ha.le,by simpa using hz.2.2⟩
  refine passage_of_edges hr hd (hda.le.trans has) hu' hB (hf.mono fun _ h => h.mono hsub)
    (hs.mono hsub)
    (hg.mono fun _ h => ⟨h.1.mono h₀,fun _ hz => h.2 _ (h₀ hz)⟩)
    (hj.mono fun _ h => ⟨h.1.mono h₀,fun _ hz => h.2 _ (h₀ hz)⟩) ?_ ?_
  · exact hp.edge hr hd hda hL hH (hf.mono fun _ h => h.mono h₁) (hs.mono h₁) hg
  · exact Grid.edge (F := fun i z => F i (-z)) hr hd hda hL hH
      (hf.mono fun _ h => h.comp differentiableOn_id.neg h₂)
      (fun ε hε => (hs ε hε).mono fun _ h _ hz => h _ (h₂ hz)) hj hm

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
