module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identified.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Exterior

/-! Lift the ordinary local test to a graph with one exterior vertex. A single physical upper bound suffices for every separated pair in every retained subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Label.Diagonal (Spread FreeBounds)
open Current.Twist.Row.Label.Diagonal renaming Local → Data
open Current.Twist.Row.Jump (tile full mem_tile)
open Critical (slidingConstant mem_box_norm)
open XY (freeState)

namespace Identified

variable {β : Band} {N s t l L H : ℕ} {K K₀ J e b : ℝ}
    {R : Finset ↥(box N)} {S : Finset (Option ↥(box N))}
    {w z : Site} {D : Finset Site} {q : Option ↥(box N) → ℝ}
    {p : Option ↥(box N) → Site}

theorem region (hH : 1 ≤ H) (hl : H+3 ≤ l)
    (hR : R.Nontrivial) (hs : 1 ≤ s)
    (hw : ∀ u ∈ box (l*s), w+u ∈ box N)
    {E : Type} [Fintype E] {G : Bridge.Graph (Option ↥(box N)) E}
    (hf : Remote.Frame G (oneRoot R) S p w (l*s)) :
    let P := place N w
    (∀ u ∈ box (3*s), (P u).val = w+u) ∧
    (∀ u ∈ box (3*s), ∀ y ∈ R, (↑(H*s:ℕ):ℝ) ≤ 4 * ‖y.val - (P u).val‖) ∧
    (∀ u ∈ box (3*s), (oneRoot R ∘ P) u = some (P u)) ∧
    Set.InjOn (oneRoot R ∘ P) (box (3*s)) := by
  intro P
  have h₀ := Nat.mul_le_mul_right s hl
  rw [Nat.add_mul] at h₀
  have he (u) (hu : u ∈ box (3*s)) : (P u).val = w+u :=
    place_eq (fun _ h => hw _ (Critical.Cut.box_subset (by omega) h)) _ hu
  have hd (v : Site) (hv : v ∈ box (3*s)) (y : ↥(box N)) (hy : y ∈ R) :
      (↑(H*s:ℕ):ℝ) ≤ 4 * ‖y.val - (P v).val‖ := by
    rw [he v hv]
    have h₁ : (↑(l*s:ℕ):ℝ) < ‖y.val-w‖ :=
      lt_of_not_ge (mt mem_box_norm.mpr (hf.exterior hR y hy))
    have h₂ := norm_le_norm_sub_add (y.val-w) v
    rw [sub_sub] at h₂
    have h₃ := (Nat.cast_le (α := ℝ)).mpr h₀
    rw [Nat.cast_add] at h₃
    linarith only [h₁,h₂,h₃,mem_box_norm.mp hv,norm_nonneg (y.val-(w+v))]
  have hu (u : Site) (hu : u ∈ box (3*s)) :
      (oneRoot R ∘ P) u = some (P u) := by
    refine ite_eq_right ?_
    intro h
    have ht := hd u hu _ h
    rw [sub_self,norm_zero,mul_zero] at ht
    exact (show (0:ℝ) < ↑(H*s:ℕ) by positivity).not_ge ht
  refine ⟨he,hd,hu,?_⟩
  intro x hx y hy h
  rw [hu _ hx,hu _ hy] at h
  exact add_left_cancel ((he x hx).symm.trans
    ((congrArg Subtype.val (Option.some.inj h)).trans (he y hy)))

theorem transfer (a : Remote.Wide β e L t) (he : 0 < e) (hb : 0 < b)
    (hJ : 0 < J) (hk : 2*J ≤ K₀) (hK : K₀ ≤ K)
    (hm : 2744 ≤ K) (hc : 288 * slidingConstant ≤ K*e)
    (ht : 1 ≤ t) (hn : (t:ℝ)^3 ≤ D.card) (hD : D ⊆ tile t z)
    (hi : tile (2*t) z ⊆ box (3*s))
    (hq : Linear.Clear (q ∘ oneRoot R) (w+z) (L*t)) :
    let g := freeGraph (in_band β.property).1.le (box N)
    let G := identify g (oneRoot R)
    let P := place N w
    let m := e * level β t ^ 2
    (∀ u ∈ box (3*s), (oneRoot R ∘ P) u = some (P u)) →
    Set.InjOn (oneRoot R ∘ P) (box (3*s)) →
    full G q (oneRoot R ∘ P) β s →
    (∀ i ∈ D, ∃ V,
      Spread g (q ∘ oneRoot R) D P (tile (2*t) z) J m b i V ∧ FreeBounds β J m b i V) →
    (∀ x ∈ box (3*s), ∀ u ∈ box (3*s), ∀ v ∈ box (3*s),
      spinTwoPoint (freeState β) (x-u) ≤ J*m →
      spinTwoPoint (freeState β) (x-v) ≤ J*m →
      fourPoint (freeState β) x x u v ≤ J*m*b →
      four G (some (P u)) (some (P v)) (some (P x)) (some (P x)) q ≤ K₀*m*b) →
    Data G q D (oneRoot R ∘ P) (tile (2*t) z) K m b := by
  intro g G P m hP hinj hfull hsp hprice
  refine a.physical he hb ht hn hD hm hc hq (hinj.mono hi)
    (fun u hu v hv => hfull u (hi hu) v (hi hv)) ?_
  intro i hmem
  obtain ⟨V,hv,hf⟩ := hsp i hmem
  have hV := hv.inside.trans hi
  have hi' : i ∈ box (3*s) :=
    hi (mem_tile.mpr (Critical.Cut.box_subset (by omega : 3*t ≤ 3*(2*t))
      (mem_tile.mp (hD hmem))))
  have hg : 0 ≤ m := mul_nonneg he.le (sq_nonneg _)
  refine ⟨V,spread hJ (hk.trans hK) hg hv hf (fun u hu => hfull u (hV hu) i hi') ?_⟩
  intro u hu v hv'
  change four G ((oneRoot R ∘ P) u) ((oneRoot R ∘ P) v) ((oneRoot R ∘ P) i)
    ((oneRoot R ∘ P) i) q ≤ _
  rw [hP u (hV hu),hP v (hV hv'),hP i hi']
  exact (hprice i hi' u (hV hu) v (hV hv') (hf.leg _ hu) (hf.leg _ hv')
    (hf.upper _ hu _ hv')).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hg) hb.le)

end Identified
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
