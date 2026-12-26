module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Matched

/-! Choose a common sign for the old density and the new local test, before summing over the terminal labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

open Integrate (Mark Pair)

variable [Fintype V] [Fintype E] {G} {t : E → ℝ} {B : ℝ}
variable (hd : Fill.Degree G) (hv : Resample.Valid G t m Δ C (C * Real.sqrt b))
  (w : Difference.Window b (2*C) (C * Real.sqrt b)) (hm : (m:ℝ)*Δ ≤ b)
  (hsmall : b*C^8 ≤ 1/256) (hs : s ∈ Ito.slab b) (θ : ℝ) (k : Fin m)

include hd hv w hm hsmall hs

theorem shift {j : Site V E} {F H : Snapshot N V E → ℝ}
    (hF : ∀ x, 0 ≤ F x) (ha : Matched G C s j F H) :
    Bands.Shift G t Δ C (C^2) (C * Real.sqrt b) (frame G θ k)
      (fun x => level G C j x.1) F H (size C) (price N G.β) (8 * Choose.cost G.β) := by
  intro y _ hy δ hd₀ hd₁ z
  have h := allow hv.center hd₀ hd₁
  refine ⟨fun neg => couple G C δ θ neg j z.2, fun neg => measurable_couple G m C δ θ neg j z.2,
    fun neg => map_couple G h θ neg j z.2 m Δ,?_⟩
  intro p hp hr
  let x := frame G θ k (Bands.output G z.2 p)
  have hl : level G C j x.1 ≤ size C :=
    le_of_sq_le_sq (hr.trans hy) (size_pos hv.center).le
  obtain ⟨neg,hneg⟩ := Choose.bound hd h hv hm hsmall θ j z p hp hl
  let p' := couple G C δ θ neg j z.2 p
  let x' := frame G θ k (Bands.output G z.2 p')
  have hp' : 0 < Bands.weight G t Δ C (C^2) (C * Real.sqrt b) z p' :=
    pos_of_mul_pos_right (hp.trans_le hneg) (Choose.cost_pos _).le
  obtain ⟨he,hu,hv'⟩ := frame_change (G := G) h θ neg j z.2 p k

  have htest := ha h x x' hl he hu hv' (frame_box w hs hv.radius θ k hp)
    (frame_box w hs hv.radius θ k hp')
  refine ⟨neg,?_,?_,?_⟩
  · rw [he]
    exact le_add_of_nonneg_left (mul_nonneg (by linarith only [h.half]) (sq_nonneg _))
  · rw [he,add_comm]
    exact add_le_add_right
      ((mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ h.pos.le)).trans hr) _
  · refine (mul_le_mul hneg htest (hF x) (hp.le.trans hneg)).trans_eq ?_
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
