module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Coefficient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For an exterior test, one report can change at the center. First remove the inner energy on each open annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
variable {E F G U V Z : Word X N → ℝ}
    [Fintype X] {p : Law (Word X N)} {b : Site → X → A} {c : Site → X → B}
variable [Nonempty X] {v : ↥(box N)}

theorem Cleared.adjust (h : Cleared P r l E) (hk : 0 < k)
    (hu : Fibre.Budget P d) (hb : BarrierBand P p b (2^d*k) r) (hc : BarrierBand P p c (2^d*k) r)
    (hx : (Fintype.card X:ℝ) ≤ P.H) (hv : v.val ∈ box r)
    (he : ∀ i, i ≠ v.val → ∀ x y, b i x = b i y ↔ c i x = c i y)
    (hw : ∀ x, |V x| ≤ P.H^12) (hV : Outside l V) :
    Moment p k (P.err (24*(d+1)+3)) (fun x =>
      Fibre.response p (chart b) d E V x - Fibre.response p (chart c) d E V x) := by
  obtain ⟨m,n,F,G,hr,hm,hn,hl,rfl,hf,hF,hg,hG⟩ := h
  have hs := hb (by omega : r ≤ n) hm (box_subset hn)
  have ht := hc (by omega : r ≤ n) hm (box_subset hn)
  have hε := pow_le_pow_of_le_one P.positive.le P.small (Nat.le_mul_of_pos_left k
    (by positivity : 0 < 2^d))
  have h₁ : ∀ x, |G x| ≤ P.H^12 := fun x => (hg x).trans (P.pow_mono (by decide))
  have h₂ : ∀ x, |F x| ≤ P.H^12 := fun x => (hf x).trans (P.pow_mono (by decide))
  have ha := Across.cancel (Across.symm (hs.across hk P.positive.le hε)) hk hu
    h₁ (hG.edge le_rfl) h₂ hF hw (hV.edge hl)
  have hz := Across.cancel (Across.symm (ht.across hk P.positive.le hε)) hk hu
    h₁ (hG.edge le_rfl) h₂ hF hw (hV.edge hl)
  have hi := hs.adapt ht (v := v) (box_subset hr hv) he hk P.positive.le le_rfl
    (P.pow_pos _) (P.pow_pos _) h₁ (hG.edge le_rfl) hw (hV.edge hl)
  have hcost : Fibre.loss d*(8*(Fintype.card X:ℝ)*P.E)*P.H^12*(P.H^12)^d ≤
      P.err (12*(d+1)+3) := by
    have ht₀ : 4*(Fintype.card X:ℝ) ≤ P.H^2 :=
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans
        (by simpa only [pow_one] using P.increase (by norm_num : (4:ℝ) ≤ 256) 1)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu.projection
      (mul_nonneg (by positivity : 0 ≤ 4*(Fintype.card X:ℝ)) (P.err_nonneg (12*(d+1))))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₀ (P.err_nonneg _)) P.pos.le).trans_eq ?_))
    · rw [Precision.err,pow_mul,pow_succ]
      ring
    rw [P.err_mul,P.err_next,show 2+12*(d+1)+1 = 12*(d+1)+3 by omega]
  rw [add_comm F G]
  exact ((ha.chain (hi.mono hcost) hk).chain hz.reverse hk).relax (by omega)

theorem SplitProfile.adjust (h : SplitProfile P r l d E) (hk : 0 < k)
    (hu : Fibre.Budget P d) (hb : BarrierBand P p b (2^d*k) r) (hc : BarrierBand P p c (2^d*k) r)
    (hx : (Fintype.card X:ℝ) ≤ P.H) (hv : v.val ∈ box r)
    (he : ∀ i, i ≠ v.val → ∀ x y, b i x = b i y ↔ c i x = c i y)
    (hw : ∀ x, |V x| ≤ P.H^12) (hV : Outside l V) :
    Moment p k (P.err (24*(d+1)+4)) (fun x =>
      Fibre.response p (chart b) d E V x - Fibre.response p (chart c) d E V x) := by
  have hh := h.compare (p := p) (i := 24*(d+1)+3) hk hu (chart b) (chart c) V 0
    (fun hD => by rw [add_zero]; exact hD.adjust hk hu hb hc hx hv he hw hV)
  rwa [add_zero] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
