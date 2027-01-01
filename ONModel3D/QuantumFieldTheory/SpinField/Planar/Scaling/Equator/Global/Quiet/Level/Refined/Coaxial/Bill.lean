module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Integrate each sector using one frame and common constants across all rational subdivisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Filter MeasureTheory
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℝ}
    {a b U u s t C E β θ ε δ K D B σ : ℝ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {X Y : ℝ → Set ℂ}

local notation "𝓜" => planeNet G.net

theorem Inputs.one (h : Inputs G ξ τ)
    (p : Charts E C β θ a b U u s t ε g X Y Q T V M N)
    {n : ℕ} {C' l R : ℝ} (he : Pencil.Shape n C' l a θ)
    (hp : Pencil.Priced G (ξ τ) a R) (hR : 0 < R)
    (hb : Stack.Buffer.Price (ξ τ) 𝓜 a (10^8) B) :
    Stack.Bound (8000000*lag E b u*R+B*a^5) (Sector.path G (ξ τ) θ g b U s t) := by
  obtain ⟨κ,κ',hk,hk',hf⟩ := p.toPacket.layout p.transit h.frame h.rotations h.line h.rigid τ
  exact Stack.layout h.vacuum h.frame p.chord.1 he p.tilt hf hp
    (lag_pos p.large p.active (p.lower.trans_le p.range.1)).le hR hb hk hk'

def Valid : Prop :=
  ∀ {E C β θ a b U u s t ε : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {Q : ℝ → Rigid}
    {T V M N : ℝ → ℝ},
    Packet E C β θ a b U u s t ε g X Y Q T V M N →
    Quantified E θ a tightness b U g Q →
    Charts E C β θ a b U u s t ε g X Y Q T V M N

theorem Inputs.prices (h : Inputs G ξ τ) (hc : Valid) (hg : Pencil.Shapes) :
    Sector.Prices G (ξ τ) := by
  intro C hC
  obtain ⟨E,hE,δ,hδ,hd⟩ := supply hC
  obtain ⟨n,C',_,l,_,ε,hε,he⟩ := hg
  obtain ⟨D,hD,σ,hσ,r,hr,hp⟩ := h.rates
  obtain ⟨B,hB,p,hp',hb⟩ := h.buffers
  let α := min (1/10^60:ℝ) (min δ (min ε (min r p)))
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨K,hK⟩ := sized hC hα
  have hk := hK.positive
  have h₀ := zero_lt_one.trans_le hC
  have h₁ := zero_lt_one.trans_le hE
  refine ⟨K,(show (10:ℝ)^28 ≤ 10^60 by norm_num).trans hK.1,total E C K D B,
    by unfold total; positivity,min σ 1,lt_min hσ one_pos,?_⟩
  intro β U hβ hU _ θ ht X Y g hs hw hu u q hv s t hi
  have ha := hv.width.1
  have hz := hU.1.trans_le hv.range.1
  have hl : α ≤ δ := (min_le_right ..).trans (min_le_left ..)
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ : (q:ℝ) ≤ 1/10^60 ∧ (q:ℝ) ≤ δ ∧ (q:ℝ) ≤ ε ∧
      (q:ℝ) ≤ r ∧ (q:ℝ) ≤ p := by
    simpa only [α,le_min_iff] using hK.width hv
  have h₇ := hK.design hC ⟨hα,min_le_left ..⟩ hβ hU.1 hv hi
  obtain ⟨ε',Q,T,V,M,N,h₈,h₉⟩ := hd h₇ ht hs hw hu h₃
    ((hK.product hα hβ hU.1 hv).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))
  have hf := h.one (hc h₈ h₉) (he _ ⟨ha,h₄⟩ _ ht) (hp q ⟨ha,h₅⟩)
    (by positivity) (hb _ ⟨ha,h₆⟩)
  exact hf.le (sum_cost hE hC hk hD hB hβ hz (h₂.trans (by norm_num)) hv) fun _ _ => le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
