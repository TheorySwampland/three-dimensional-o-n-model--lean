module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Nearby
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every finite free graph has the same three-site upper bound.
The mark is read before taking a volume limit, even when the two
ordinary endpoints coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

def Occupation (V : Annulus) (U : ℝ) (N j : ℕ) : Prop :=
  ∀ x, (marked τ N j x).read (Record.Contact.Nearby V j x) ≤ U * leg τ j

theorem insertion_le (N : ℕ) (e : Site × Site) (x : Site) :
    insertion τ N e x ≤ fourPoint ν e.1 e.2 x x := by
  have hb := (in_band τ.property).1.le
  unfold insertion
  split
  · rename_i h
    have he := Arrival.four_le_free hb (Λ := box N)
      ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩ ⟨x,h.2.2⟩ ⟨x,h.2.2⟩
    rw [Arrival.four,Sector.residual_pair _ zero_le_one,pairResponse_eq,
      Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul,sq,freeGraph_fourPoint] at he
    simp only [Pi.one_apply,Real.sqrt_one,one_mul] at he
    exact (div_le_div_of_nonneg_right he zero_le_two).trans
      (half_le_self (fourPoint_nonneg hb _ _ _ _))
  exact fourPoint_nonneg hb _ _ _ _

theorem occupation (hd : Density 1 c) (hc : 0 < c) (hg : Reheat.Growth η A C)
    (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/4) (hm : 20 ≤ V.a * 2^V.L) :
    ∃ U > (0:ℝ), ∀ b : Band, ∀ j ≥ V.L, (2:ℝ)^j * m b ≤ 1 →
      ∀ N, Occupation b V U N j := by
  obtain ⟨U,hU,hu⟩ := three hd hc hg hA hη hη' V.L
  refine ⟨U,hU,fun b j hj hw N x => ?_⟩
  let E := ends (V.a/2) (V.A+V.a/2) j x
  have he : E ⊆ window j := Finset.filter_subset _ _
  have hp := (in_band b.property).1
  have hx : 0 < Threshold.axial (XY.freeState b) (2^j) := free_axial_pos hp _
  have hy := leg_pos hp j
  have ht := unit_pos b j
  have hv : 0 < ((window j).card : ℝ) := pos_of_mul_pos_left (inv_pos.mp ht) hx.le
  have hh (e : Site × Site) (he : e ∈ E) :
      insertion b N e x ≤ U * leg b j * Threshold.axial (XY.freeState b) (2^j) := by
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    have hs := Record.Contact.inside_scale hm (Nat.sub_add_cancel hj).le
    exact (insertion_le ..).trans (hu b j hw hj x _ _ (hs.trans h₁.1) (hs.trans h₂.1))
  change (marked b N j x).read (fun u => u.1 ∈ E) ≤ _
  rw [marked_read b x he]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hh) ht.le).trans ?_
  rw [nsmul_eq_mul,unit,inv_mul_le_iff₀ (mul_pos hv hx)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he))
    (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
