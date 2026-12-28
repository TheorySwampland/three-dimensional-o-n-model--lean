module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Point

/-! A single patch for the ordinary marked bridge. First choose the
geometric constants, then the temperature and both radii. The outer
charge record and the comparison of charge ratios are not used here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (B)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)

variable {α ρ C : ℝ}

/-- The same three inner sets work for every temperature and every
outer radius, even when only the two ordinary histories and the
inner charge history are supplied. -/
theorem fixed {p : ℝ} (hp : 1 ≤ p) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) :
    ∃ δ K L : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < L ∧ ∀ᶠ i : ℕ in atTop,
      ∃ U V Y : Finset Site, ∀ (β : Band) (j : ℕ), i+2 ≤ j →
        Charge.Regular (boxSum (XY.freeState β)) p C (2^i) →
        Charge.Regular (boxSum (XY.freeState β)) p C (2^j) →
        Charge.Regular (B (XY.freeState β)) (-ρ) C (2^i) →
        Patch (XY.freeState β) (2^i) (2^j) δ K L U V Y := by
  obtain ⟨K,hK,ho⟩ := outer hp hC
  have hk := zero_lt_one.trans_le hK
  have hf := NearLeg.factor_pos
  obtain ⟨d,hd,hg⟩ := gain hp hC
    (show 0 < K^2 * (3 * NearLeg.factor + 1) by positivity)
  obtain ⟨δ,hδ,hw⟩ := inner d hd
  obtain ⟨Z,hZ,hz⟩ := Ratio.control hρ hρ'
  let L := Z * slidingConstant * K * (((2:ℝ)^d)^ρ * C)
  have hc := zero_lt_one.trans_le hC
  have hs := slidingConstant_pos
  have ht := zero_lt_one.trans_le hZ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ho
  refine ⟨δ,K,L,hδ,hK,by unfold L; positivity,?_⟩
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop N] with i hi hn
  obtain ⟨U,V,Y,hU,hV,hY,hu,hv,hy,hgap,hshort⟩ := hw i hi
  refine ⟨U,V,Y,?_⟩
  intro β j hij hr hR hb
  have hν := Active.band β
  have hsep : 4 * (2:ℕ)^i ≤ 2^j := by
    rw [show (4:ℕ) = 2^2 from rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm := hN j (by omega) hν hR hsep
  have hy' : Y ⊆ box (5*2^i/2) := hy.trans (Critical.Cut.box_subset (by omega))
  refine ⟨hU,hV,hY,hu,hv,hy,hgap,
    fun x hx z hz' => (hm x hx z hz').1,?_,?_,?_⟩
  · intro x hx u hu' y hym
    rw [sq,mul_assoc]
    exact (hm x hx y (hy' hym)).1.trans
      (mul_le_mul_of_nonneg_left (hm x hx u (hu hu')).2 hk.le)
  · exact fun v hv' y hym => hg hν i hi hr _ (hshort v hv' y hym).1
  · intro x hx v hv' y hym
    exact short_error hν hZ (hz β β.property) hb hi (by omega : i ≤ j)
      (remote_gap hsep hx (hy' hym)).1 (hshort v hv' y hym).2 (hm x hx y (hy' hym)).2

theorem obtain_at (hα : 0 < α) (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) :
    ∃ δ K L : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < L ∧ ∀ᶠ i : ℕ in atTop,
      ∀ (β : Band) (j : ℕ), i+10 ≤ j →
        Charge.Regular (boxSum (XY.freeState β)) (1+α) C (2^i) →
        Charge.Regular (boxSum (XY.freeState β)) (1+α) C (2^j) →
        Charge.Regular (B (XY.freeState β)) (-ρ) C (2^i) →
        ∃ U V Y : Finset Site, Patch (XY.freeState β) (2^i) (2^j) δ K L U V Y := by
  obtain ⟨δ,K,L,hδ,hK,hL,h⟩ := fixed (show 1 ≤ 1+α from le_add_of_nonneg_right hα.le)
    (show 0 ≤ ρ by linarith only [hρ]) hρ' hC
  refine ⟨δ,K,L,hδ,hK,hL,?_⟩
  filter_upwards [h] with i hi β j hij hr hR hb
  obtain ⟨U,V,Y,hp⟩ := hi
  exact ⟨U,V,Y,hp β j (by omega) hr hR hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
