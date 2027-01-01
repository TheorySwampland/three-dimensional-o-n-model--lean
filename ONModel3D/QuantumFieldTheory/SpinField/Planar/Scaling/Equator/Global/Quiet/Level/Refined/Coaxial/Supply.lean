module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Peg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Charts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Choose the common frame constant before fixing the error tolerance and the geometric threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}


variable {δ δ₁ δ₂ : ℝ}

def Supply (C E δ : ℝ) :=
  ∀ {β θ a b u U s t : ℝ} {g : Chart} {X Y : ℝ → Set ℂ},
    Design a b U u s t → θ ∈ belt → Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
    a ≤ δ → b*u ≤ δ*a^2 →
    ∃ ε Q T V M N, Packet E C β θ a b U u s t ε g X Y Q T V M N ∧
      Quantified E θ a tightness b U g Q

theorem combine (hC : 1 ≤ C) (hE : 1 ≤ E)
    (he : ε ∈ Ioc (0:ℝ) (1/10^100))
    (ho : Stack.Portal.ExactOffer C (252*C) ε δ₁ E)
    (hq : Quantitative E tightness ε δ₂) :
    Supply C E (min δ₁ δ₂) := by
  intro β θ a b u U s t g X Y d ht hs hw hr ha hb
  have hp : b*u ≤ δ₁*a^2 :=
    hb.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg a))
  have hu := d.lower.trans_le d.range.1
  have hi := ((mul_le_mul_of_nonneg_right ((leading s a b).bound d.active) hu.le).trans hp)
  have hj := ((mul_le_mul_of_nonneg_right ((trailing t a b).bound d.active) hu.le).trans hp)
  obtain ⟨Q,T,V,M,N,hv,hx⟩ := ho θ ht hs hw hr u d.size_range
    a (d.width_range (ha.trans (min_le_left ..))) hi hj (d.sample hC hs hw)
  exact ⟨ε,Q,T,V,M,N,⟨d,ht,hs,hw,hr,hE,he,hv,hx⟩,hq ht hs hw hr
    (d.width_range (ha.trans (min_le_right ..))) d.lower.le d.range.1 d.active
      (hb.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg a)))
      (leading ..) (trailing ..) d.distinct hv hx⟩

theorem supply (hC : 1 ≤ C) :
    ∃ E ≥ (1:ℝ), ∃ δ > (0:ℝ), Supply C E δ := by
  obtain ⟨E,hE,ho⟩ := Stack.Portal.exact_offer hC (show 1 ≤ 252*C by linarith only [hC])
  obtain ⟨η,hη,hη'⟩ := Normalized.stable hE (by norm_num [tightness] : 0 < tightness)
  let ε := min η (1/10^100)
  have he : 0 < ε := lt_min hη (by norm_num)
  obtain ⟨δ₁,h₁,ho⟩ := ho ε he
  obtain ⟨δ₂,h₂,hq⟩ := hη' ε ⟨he,min_le_left ..⟩
  exact ⟨E,hE,min δ₁ δ₂,lt_min h₁.1 h₂,combine hC hE ⟨he,min_le_right ..⟩ ho hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
