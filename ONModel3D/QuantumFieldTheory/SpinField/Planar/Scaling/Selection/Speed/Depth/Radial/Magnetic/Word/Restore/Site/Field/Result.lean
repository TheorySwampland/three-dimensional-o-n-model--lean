module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Word
import Mathlib.Tactic.Linarith

/-! Obtain the actual field calibration with a common rate, positive survey
masses and a bounded sequence converging to each joint stationary point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Joining
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ]
    {F : Frame κ} {b : Book κ}
    {m g : ℕ} {ψ : RealTest} {p σ L lo hi ε : ℝ}

variable {Q : FieldLaw 2}

theorem calibrated_field (hψ : Pack.Probe Q ψ) (hp : p ≤ 1) (hσ : 0 < σ)
    (hL : 0 < L) (hl : 0 < lo) (hh : 0 < hi)
    (hm : F.period = (width m:ℝ)) (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (K : Channel (width m) (A × Tag.Bits)) :
    PricedFamily ψ p σ L lo hi m g K b ε F := by
  obtain ⟨R,hR,M,hM,E,_,hb⟩ := uniform_budget (A := A) hψ hp hσ hL hl hh
  let C := max 1 (max E (2*denominator m g))
  have hC : 1 ≤ C := le_max_left ..
  have hE : E ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hd : 2*denominator m g ≤ C := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨A₀,hA,c,hc,ρ,hρ,hv⟩ := layout_uniform hm hτ he hg hε hσ hC hd R
  obtain ⟨P,hP,hprice⟩ := survey_expense hm hτ hg hε
  refine ⟨M,hM,C,hC,fun B hB => ⟨B*P,one_le_mul_of_one_le_of_one_le hB hP,
    A₀,hA,loss C R,loss_nonneg hC hR,c,hc,ρ,hρ,?_⟩⟩
  intro μ W k δ G s hG hu hs hmarkov ht hδ hδ' ha hsub
  obtain ⟨ℓ,hℓ,hℓ',hz,hm⟩ := hb s hG hu hδ hδ' ha
  have h₀ := hℓ'.trans hE
  have h₁ : ℓ⁻¹ ≤ C := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hℓ.le).trans h₀
  have hprod : Product.Priced μ W δ ℓ m g C B := hsub hm ℓ hℓ h₁
  intro t j hj w hw
  have ht₀ := hv s.conformal t j hj w hw
  refine field_word s hG K hu hs hψ hδ.le (by linarith only [hδ',hp,hσ]) hC hR
    hσ (by linarith only [hδ',hp,hδ]) hℓ h₀ hz ht hmarkov
    ht₀ hprod ?_
  obtain ⟨x,d,hx,_⟩ := ht₀
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hprice t j w hw (fun i => (hx.range i).large))
    (zero_le_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
