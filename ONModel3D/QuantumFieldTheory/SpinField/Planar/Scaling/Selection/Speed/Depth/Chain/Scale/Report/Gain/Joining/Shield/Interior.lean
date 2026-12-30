module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Page

/-! Discarding parts of the exterior does not affect
the floor needed in the likelihood comparison. Only a full word in
the shorter box enters that floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

open Carrier.Balance (Marginals InteriorCost crop_zero Image)
open Meet.Reading (project)
open Critical.Cut (box_subset)

def Payment (d D κ c B : ℝ) := ∀ n : ℕ,
  (1+|log (κ^(box n).card)|) * (D*(1+(n:ℝ))^3*exp (-(d*n))) ≤ B*exp (-(c*n))

variable [Fintype F] [Fintype C] [MeasurableSpace F] [MeasurableSpace C]
    {z : Letters (F × C)} {P : Marginals F} {K : F → Law C}

theorem Source.short {T : Marginals (F × C)} (h : Source T z κ)
    (hN : box n ⊆ box N) (S : Finset Site) (x : Word (F × C) N) :
    κ^(box n).card ≤ Trace.mass univ (T N).mass (mask (box n) S) (mask (box n) S x) := by
  have hu : Image (T N) (T n) (project hN) := by
    rw [← crop_zero hN]
    exact h.coherent (by rwa [Carrier.Tier.move_zero])
  have he : Trace.mass univ (T N).mass (project hN) (project hN x) = (T n).mass (project hN x) :=
    hu (project hN x)
  refine (h.floor _ _).trans (he.symm.trans_le (key_mono _ _ _ _ _ ?_))
  intro y hy
  refine mask_eq.mpr fun j hj => ?_
  have hh : y j = x j := congrFun hy ⟨j.val,hj⟩
  rw [hh]
  simp

variable [Nonempty F] {c B : ℝ}

theorem interior (h : Source (joint P K) z κ) (hw : Wall z d D)
    (hκ : 0 < κ) (hB : Payment d D κ c B) : InteriorCost P K c B := by
  intro m n N U hm hn hN hu _ S
  have hN' := box_subset hN
  have ht : Bound ((joint P K N).mass) (box m) (box n) (D*(1+(n:ℝ))^3*exp (-(d*n))) := by
    have hb := hw (i := 0) (V := box N) hm hn (by
      rw [Trace.window,Carrier.Tier.move_zero]
      exact hN')
    rw [Trace.window,Trace.window,Carrier.Tier.move_zero,Carrier.Tier.move_zero] at hb
    rw [show (joint P K N).mass = entries z (box N) from funext (h.mass N)]
    exact hb
  exact (page_cost (P N) K (pow_pos hκ _) (box_subset (by omega : m ≤ n)) hu S ht
    (h.short hN' S)).trans (hB n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
