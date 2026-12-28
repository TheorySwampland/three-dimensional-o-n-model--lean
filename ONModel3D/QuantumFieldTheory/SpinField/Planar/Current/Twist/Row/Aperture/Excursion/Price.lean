module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Closed

/-! Rejoin the two legs ending in the original and the translated
window. The estimate is uniform in every admissible terminal label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Record.Contact (WeakHit)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos)

variable {ν : Law} {B U : ℕ} {K C : ℝ}

def factor (U : ℕ) (K C : ℝ) := C + C * ((U:ℝ)^3 * (K * 21^3 * C))

theorem factor_pos (U : ℕ) (hK : 0 < K) (hC : 0 < C) : 0 < factor U K C := by
  unfold factor
  positivity

theorem restore (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit ν B K N i z)
    (hr : Room N o r) (hsize : 4*(2^i + (B+1)*2^i) ≤ r)
    (hU : 1 ≤ U) (hu : 2*r ≤ U*2^i)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : Clean q o r) (hx : dist x.val o ≤ 2^i)
    (ha : 8*(r:ℝ) ≤ dist a.val o)
    {J : Type} (S : Finset J) (F : J → ↥(box N)) (hn : S.Nonempty)
    (hf : ∀ z ∈ S, 2*(r:ℝ) ≤ dist (F z).val o ∧ (2:ℝ)^i < dist (F z).val a.val) :
    price (graph N) q x a (outside o r) (mean (graph N) S F) ≤
      ENNReal.ofReal (factor U K C * axial ν (2^j) * amplitude ν (2^j)) := by
  have hloop := closed hν hB hK hs hij ht hr hsize hU hu hq hq' hc hx
  have hd : 4*(2:ℝ)^i ≤ r := by exact_mod_cast (show 4*(2:ℕ)^i ≤ r by omega)
  have hp : 0 < (2:ℝ)^i := by positivity
  have hax : (2:ℝ)^i < dist x.val a.val := by
    linarith only [ha,hd,hp,hx,dist_triangle_left a.val o x.val]
  have ha' : outside o r a := by change (r:ℝ) ≤ _; linarith only [ha,hd,hp]
  refine price_mean (graph N) S F hn fun z hz => ?_
  obtain ⟨hz₁,hz₂⟩ := hf z hz
  have hzx : (2:ℝ)^i < dist x.val (F z).val := by
    linarith only [hz₁,hd,hp,hx,dist_triangle_left (F z).val o x.val]
  have hz' : outside o r (F z) := by change (r:ℝ) ≤ _; linarith only [hz₁,hd,hp]
  refine (arm (graph N) hq hz' ha').trans ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal (hs.mixed hq' hzx hax))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (hs.ordinary hq' hz₂)) hloop)).trans_eq ?_
  have hC := hs.pos
  have hg := axial_pos hν (2^j)
  have hb := amplitude_pos hν (2^j)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold factor
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
