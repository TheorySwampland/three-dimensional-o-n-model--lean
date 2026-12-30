module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent heights in the presence of a fixed profile. The weight of
a height cell may be multiplied by a bounded factor and a bounded weight
may be added, both arbitrary functions of the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter.Window (Near)
open Recovery.Letter.Height
open Mesh.Height.Minimum (cube)
open Block.Band (info Offered start stop unit margin)
open Block (center width)
open scoped ENNReal Topology Classical

/-- A panel with a fixed factor and a fixed additional weight. -/
def loaded (κ g : Site → ℝ) (Y : Ramp.Panel) : Ramp.Panel where
  support := Y.support
  weight x := κ x * Y.weight x + g x

theorem motion_loaded {n : ℕ} {M K m : ℝ} {y : Site} {R : ℕ} {a b : Fin n → ℝ} {S : Finset Site}
    {d : Site → Fin n → ℝ} {Y : (Fin n → ℝ) → Ramp.Panel} {κ g : Site → ℝ} (hm : 0 ≤ m)
    (hM : 0 < M) (hK : 1 ≤ K) (hκ : ∀ x, κ x ∈ Set.Icc 1 K) (hg : ∀ x, g x ∈ Set.Icc 0 (K*m))
    (h : Ramp.Shell.Motion M m y R a b S d Y) :
    Ramp.Shell.Motion (K*M+K) m y R a b S (fun z i => κ z * d z i)
      (fun u => loaded κ g (Y u)) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hκ₀ (x : Site) : 0 ≤ κ x := zero_le_one.trans (hκ x).1
  have hMK : M ≤ K*M+K := by
    have := mul_le_mul_of_nonneg_right hK hM.le
    linarith only [this,hK₀]
  refine ⟨h.support,fun u hu z hz => ?_,fun z hz i => mul_nonneg (hκ₀ z) (h.sign z hz i),
    fun z hz i hn => ?_,fun i z hz => ⟨(h.lower i z hz).1,?_⟩,fun u hu i t ht z hz => ?_⟩
  · have hb := h.bound u hu z hz
    have h₁ := mul_le_mul (hκ z).2 hb.2 hb.1 hK₀.le
    have h₂ := (hg z).2
    exact ⟨add_nonneg (mul_nonneg (hκ₀ z) hb.1) (hg z).1,by
      change κ z * (Y u).weight z + g z ≤ _
      linarith only [h₁,h₂]⟩
  · rw [h.fixed z hz i hn,mul_zero]
  · obtain ⟨hz',hl⟩ := h.lower i z hz
    have hd := h.sign z hz' i
    refine (div_le_div_of_nonneg_left hm hM hMK).trans (hl.trans ?_)
    exact le_mul_of_one_le_left hd (hκ z).1
  · change κ z * (Y (Function.update u i t)).weight z + g z =
      κ z * (Y u).weight z + g z + (t-u i) * (κ z * d z i)
    rw [h.affine u hu i t ht z hz]
    ring

variable {I : Type} [Fintype I] {n L : ℕ} {c v : Site} {C : Near × I → Finset Site}
    {tag : Near × I → Bool} {m δ : ℝ} {ν : Mesh.Grid.Law} {M K : ℝ} {J : Finset Site} {E : ℝ≥0∞}
    {κ g : Site → ℝ}

theorem loaded_side (h : Test n c L v C tag) (hJ : J ∈ Block.pinsets v) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hM : 3 ≤ M) (hl : 1 / M ≤ δ) (hK : 1 ≤ K)
    (hκ : ∀ x, κ x ∈ Set.Icc 1 K) (hg : ∀ x, g x ∈ Set.Icc 0 (K*m))
    (hs : Offered ν n (K*M+K) (margin n) m (width L) E) {a : Near × I → ℝ}
    (ha : a ∈ base (Near × I) δ) (b : Bool) :
    (∫⁻ u in cube (Fin n), info ν c L v J b (loaded κ g (family c L v C tag m δ a b u))) ≤ E := by
  have ht := motion_loaded (zero_le_one.trans hm) (by linarith only [hM]) hK hκ hg
    (h.motion b (zero_le_one.trans hm) hd hM hl ha)
  have hpow : m ≤ m ^ 3 := le_self_pow₀ hm (by decide)
  have hw := hs (center c L v) (exterior 0) (unit b) (Block.Band.unit_eq b)
    m le_rfl hpow _ _ _ _ (Block.Band.source_subset c L v b)
    (Block.Band.sink_disjoint c v hL b) (Block.Band.sink_subset c L v b)
    (Block.Band.pins_subset c L hJ) (Block.pinsets_rect c L hJ)
    (h.subset b) _ _ _ _ (Block.Band.layout n) ht
  simp only [info,Block.Band.law_eq]
  exact hw

theorem loaded_info (h : Test n c L v C tag) (ν : Mesh.Grid.Law) (J : Finset Site)
    (m δ : ℝ) (a : Near × I → ℝ) (q : Fin (n+n) → ℝ) (b : Bool) (κ g : Site → ℝ) :
    info ν c L v J b (loaded κ g (table C tag m (a + shift c L v C tag δ q) b)) =
      info ν c L v J b (loaded κ g (family c L v C tag m δ a b (half b q))) := by
  have hr : (loaded κ g (table C tag m (a + shift c L v C tag δ q) b)).read =
      (loaded κ g (family c L v C tag m δ a b (half b q))).read := by
    unfold Ramp.Panel.read loaded family
    refine Finset.image_congr ?_
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_targets.mp hx
    simp only [h.weight hx,Pi.add_apply,Recovery.Letter.Height.shift,hi]
  simp only [info,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
