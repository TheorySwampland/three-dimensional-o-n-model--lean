module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Trade
import Mathlib.Tactic.Abel

/-! A finite array of translation differences at one common radius. We perform all algebra before the conversion to unit translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {P : Precision} {k N n i j : ℕ} {X Y Z : Hilbert q}

def Turn (P : Precision) (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x)
    (k N i : ℕ) (X : Hilbert q) : Prop :=
  ∃ R : Site → Hilbert q, (∀ v ∈ box N, FixedOn hq N (R v) ∧ NormLE q k (P.H^i) (R v)) ∧
    NormLE q k (P.err i) (X - displacement hh N R)

theorem Turn.relax (h : Turn P hh hq k N i X) (e : i ≤ j) : Turn P hh hq k N j X := by
  obtain ⟨R,hR,he⟩ := h
  exact ⟨R,fun v hv => ⟨(hR v hv).1,(hR v hv).2.mono (P.pow_mono e)⟩,he.mono (P.err_mono e)⟩

theorem Turn.small (h : NormLE q k (P.err i) X) : Turn P hh hq k N i X := by
  refine ⟨fun _ => 0,fun _ _ => ⟨fun _ _ => map_zero _,(NormLE.zero q k).mono (P.pow_pos _).le⟩,?_⟩
  simpa [displacement] using h

theorem Turn.approximate (h : Turn P hh hq k N i X) (hk : 2 ≤ k) {e : ℝ} (he : 0 < e) :
    ApproxShifts hh hq k e (pathCost e N (P.H^i)) (P.err i) X := by
  obtain ⟨R,hR,hr⟩ := h
  obtain ⟨B,hB,hb⟩ := displace hh hk he hR
  refine ⟨0,B,hB,?_⟩
  rwa [zero_smul,zero_add,← hb]

theorem Turn.sub (hx : Turn P hh hq k N i X) (hy : Turn P hh hq k N j Y) (hk : 0 < k) :
    Turn P hh hq k N (max i j+1) (X-Y) := by
  obtain ⟨R,hR,hr⟩ := hx
  obtain ⟨S,hS,hs⟩ := hy
  refine ⟨fun v => R v - S v,fun v hv => ⟨(hR v hv).1.sub (hS v hv).1,
    (((hR v hv).2.sub (hS v hv).2 hk).mono (P.plus le_rfl le_rfl))⟩,?_⟩
  have he : displacement hh N (fun v => R v-S v) = displacement hh N R - displacement hh N S := by
    simp only [displacement,map_sub,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sub_sub_sub_comm ..
  rw [he,sub_sub_sub_comm X]
  exact (hr.sub hs hk).mono (P.err_plus ..)

theorem Turn.add (hx : Turn P hh hq k N i X) (hy : Turn P hh hq k N j Y) (hk : 0 < k) :
    Turn P hh hq k N (max i j+1) (X+Y) := by
  obtain ⟨R,hR,hr⟩ := hx
  obtain ⟨S,hS,hs⟩ := hy
  refine ⟨fun v => R v + S v,fun v hv => ⟨fun m hm => ?_,
    (((hR v hv).2.add (hS v hv).2 hk).mono (P.plus le_rfl le_rfl))⟩,?_⟩
  · rw [map_add,(hR v hv).1 m hm,(hS v hv).1 m hm]
  have he : displacement hh N (fun v => R v+S v) = displacement hh N R + displacement hh N S := by
    simp only [displacement,map_add,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_sub_add_comm ..
  rw [he,add_sub_add_comm]
  exact (hr.add hs hk).mono (P.err_plus ..)

theorem Turn.neg (h : Turn P hh hq k N i X) : Turn P hh hq k N i (-X) := by
  obtain ⟨R,hR,hr⟩ := h
  refine ⟨fun v => -R v,fun v hv => ⟨fun m hm => ?_,lp_neg (hR v hv).2⟩,?_⟩
  · rw [map_neg,(hR v hv).1 m hm]
  have he : displacement hh N (fun v => -R v) = -displacement hh N R := by
    simp only [displacement,map_neg,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by abel
  rw [he,neg_sub_neg]
  exact hr.reverse

theorem Turn.chain (hx : Turn P hh hq k N i (X-Y)) (hy : Turn P hh hq k N j (Y-Z))
    (hk : 0 < k) : Turn P hh hq k N (max i j+1) (X-Z) := by
  simpa only [sub_add_sub_cancel] using hx.add hy hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
