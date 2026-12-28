module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Joint

/-! Cover the excursion of the middle word by cubes on its outer
exit surface. Restoring the two complete exterior words pays one
ordinary axial correlation and two charge amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Record.Contact (WeakHit Annulus)
open Scaling.Thermal.Length
open Threshold (betaChi_pos axial axial_pos)
open Qualification (amplitude amplitude_pos)

variable {ν : Law} {B L U R s : ℕ} {K C T H δ : ℝ}

def coefficient (U L : ℕ) (K C T : ℝ) :=
  (U:ℝ)^3 * Linear.price T (L+8)^2 * factor U K C ^ 2 + 1

theorem coefficient_pos (U L : ℕ) (K C T : ℝ) : 0 < coefficient U L K C T := by
  unfold coefficient
  positivity

theorem paid (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit ν B K N i z)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root betaChi_pos.le T N L i)
    (h : Size B L U i r s R t) (hN : Room N o R)
    (hx : dist x.val o ≤ 2^i) (hy : dist y.val o ≤ 2^i)
    (ha : 4*(R:ℝ) ≤ dist a.val o) (hb : 4*(R:ℝ) ≤ dist b.val o) :
    (∑' v, ∑' u, ∑' w, mark (outside o R) u * atom a x y b v u w) ≤
      ENNReal.ofReal (coefficient U L K C T * axial ν (2^j) * amplitude ν (2^j)^2) := by
  obtain ⟨hU,ht₀,ht₁,h₁,h₂,h₃⟩ := h.basic
  have hd : (2:ℕ)^i ≤ t := by
    rw [h.width]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hx' : ¬ outside o R x := by
    apply not_le.mpr
    exact hx.trans_lt (by exact_mod_cast (show (2:ℕ)^i < R by omega))
  let D := ENNReal.ofReal (Linear.price T (L+8)^2 / axial ν (2^j)) *
    ENNReal.ofReal (factor U K C * axial ν (2^j) * amplitude ν (2^j)) ^ 2
  refine (joint a x y b (outside o R)).trans ?_
  refine (cover (C := D) zero_le_one hx' ht₀ ht₁ hU
    (h.cap.trans (Nat.mul_le_mul_left _ hd)) _ (fun z hz hl =>
      tube hν hB hK hs hij ht hL hT hr h ⟨hz,hl,h.wide⟩ hN hx hy ha hb)).trans ?_
  have hg := axial_pos hν (2^j)
  have hc := amplitude_pos hν (2^j)
  have hf := factor_pos U hK hs.pos
  unfold D
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = ((U:ℝ)^3 * Linear.price T (L+8)^2 * factor U K C ^ 2) *
        axial ν (2^j) * amplitude ν (2^j)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hg.le) (sq_nonneg _)

theorem entry_bound (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit ν B K N i z)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root betaChi_pos.le T N L i)
    (h : Size B L U i r s R t) (hN : Room N o R)
    (V : Annulus) (hR : 4*(R:ℝ) ≤ V.a/3*2^j) (hH : (R:ℝ) ≤ H) (hδ : δ ≤ 2^i)
    (w : Site) (e : Site × Site) :
    (∑' v, ∑' u, ∑' p, entry V N j δ H w o e v u p) ≤
      ENNReal.ofReal (coefficient U L K C T * axial ν (2^j) * amplitude ν (2^j)^2) := by
  by_cases hm : w ∈ box N ∧ o ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N
  · by_cases hg : Good V j δ w o e
    · let x : ↥(box N) := ⟨w,hm.1⟩
      let y : ↥(box N) := ⟨o,hm.2.1⟩
      let a : ↥(box N) := ⟨e.1,hm.2.2.1⟩
      let b : ↥(box N) := ⟨e.2,hm.2.2.2⟩
      refine le_trans ?_ (paid hν hB hK hs hij ht hL hT hr h hN
        (x := x) (y := y) (a := a) (b := b) (hg.1.trans hδ)
        (by simp [y]) (hR.trans hg.2.2.2.1) (hR.trans hg.2.2.2.2))
      refine tsum_le_tsum fun v => tsum_le_tsum fun u => tsum_le_tsum fun p => ?_
      rw [entry,dite_eq_left hm]
      split
      · next he =>
        obtain ⟨v,hv,hf⟩ := he.2
        rw [mark,ite_eq_left (show ∃ z ∈ u, outside o R z from ⟨v,hv,hH.trans hf⟩),one_mul]
      exact zero_le
    simp [entry,hm,hg]
  simp [entry,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
