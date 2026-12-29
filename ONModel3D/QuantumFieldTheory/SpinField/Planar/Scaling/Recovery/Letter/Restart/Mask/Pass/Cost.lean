module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Height

/-! Deleting the central letter changes each input by at most
one stencil coefficient. The resulting variation estimate is
uniform in the input word and survives every probability mixture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory StatisticalMechanics Critical Filter Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Layer.Band.Tree (one combine)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {R : Tag.Vector I → Law A} {K t Δ : ℝ}
    (ψ : RealTest) (f : I → RealTest)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest)

omit [Fintype A] in
private theorem reading_bound {m : ℕ} {W z : ℝ} {w : Site → ℝ} (hz : 0 ≤ z)
    (h : ∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3) (j : Fin 2) (a : Word (A × Tag.Bits) m) :
    |Draw.reading m Tag.mark z w j a - Draw.reading m Tag.mark z (weight w) j a| ≤
      W/(width m:ℝ)^3 * z := by
  have h₀ : (0 : Site) ∈ box m := by simp only [mem_box_norm,norm_zero,Nat.cast_nonneg]
  let o : ↥(box m) := ⟨0,h₀⟩
  rw [Draw.reading,Draw.reading,Draw.sample,Draw.sample,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp only [o,weight,ite_true,zero_mul,sub_zero,abs_mul,Tag.abs_mark,mul_one,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right (h 0 h₀) hz
  intro i _ hi
  have hn : i.val ≠ 0 := fun h₁ => hi (Subtype.ext h₁)
  simp only [weight,ite_false,hn,sub_self]

private theorem bind_bound {U : Type} [Fintype U] (p : Law U)
    (F G : U → Law A) (b : ℝ) (h : ∀ u, Draw.variation (F u) (G u) ≤ b) :
    Draw.variation (p.bind F) (p.bind G) ≤ b := by
  refine le_trans ?_ ((p.mean_mono h).trans_eq (p.mean_const b))
  simp only [Draw.variation]
  rw [p.mean_sum _ (fun a u => |(F u).mass a - (G u).mass a|)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Law.bind_mass,Law.bind_mass,← p.mean_sub]
  exact p.abs_mean_le _

theorem distance (h : Draw.Stable R K) (ht : 0 < t) (ht' : t ≤ 1)
    (hΔ : Δ < 3) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) (i : Site) (σ : Ω),
        ((one P m (update ψ f R e freq g m z t)).output.distance
          (one P m (Tag.update ψ f R e freq g m z t)).output i σ) ≤ η := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hT := Normalize.stable J (Tag.channel_stable e freq h) ht ht'
  let B := (K + 2 * (e.val * |freq|)) *
    ((1+t⁻¹) / t * Fintype.card (Tag.Slot I J))
  have hc := (height_limit W hΔ).const_mul B
  rw [mul_zero] at hc
  filter_upwards [hc.eventually_le_const hη] with m hm
  intro z L P i σ
  refine bind_bound _ _ _ η fun a => ?_
  refine (hT.bound _ _).trans ((mul_le_mul_of_nonneg_left ?_ hT.nonneg).trans hm)
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₀ : (0 : Site) ∈ box m := by simp only [mem_box_norm,norm_zero,Nat.cast_nonneg]
  have hw' := (abs_nonneg _).trans (hw m (.inl (none,0)) 0 h₀)
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hw' hz)).mpr fun d => by
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact reading_bound hz (hw m d) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
