module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Family
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Outer
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Product
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Average

/-! Pointwise in the radii, compare the angular test with independent
free and independently wired sections, os/vector/bridge.md, lines 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}
open Twist (average connected conditional)
variable [Fintype T]

def error (β : ℝ) (k : Fin 3) (L w : ℕ) : ℝ :=
  (1296 * β * Real.pi^2 / w) * ((face k L).card : ℝ)

def weight (β : ℝ) (p : Site →+ T) (ρ : T → ℝ) (k : Fin 3)
    (L w : ℕ) (a : ℤ) : (T → Circle) → ℝ :=
  graphWeight Prod.fst (torusTarget p) (induced β p ρ (slab k L a (w+1)))

namespace Chart
variable (H : Chart p k L w t) (hK : Fintype.card K ≤ 3)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    {F : K → (T → Circle) → ℝ} (hf : ∀ b, Continuous (F b)) (hp : ∀ b z, 0 ≤ F b z)
    (hd : ∀ b z v, (∀ x ∈ region p k L (t b) 0, z x = v x) → F b z = F b v)

include H hK hβ hρ hb hf hp hd

theorem upper :
    average (graphWeight Prod.fst (torusTarget p) (coupling β p ρ)) (fun z => ∏ b, F b z) ≤
      Real.exp (error β k L w) * ∏ b, average (weight β p ρ k L w (t b)) (F b) := by
  have hw := H.pos
  obtain ⟨f,hs,ht,he⟩ := H.inner_trial hK hβ
    (fun e => (H.reduced_le hβ hρ e).trans (coupling_le p hβ hρ hb e))
  have hu := (H.separates hβ hρ).average_le f hs ht he
    (continuous_finsetProd Finset.univ (fun b _ => hf b))
    (fun z => Finset.prod_nonneg fun b _ => hp b z) (fun z v hv =>
      Finset.prod_congr rfl fun b _ => hd b z v fun x hx => hv x (region_subset _ _ _ _ _ b hx))
  refine hu.trans_eq (congrArg (Real.exp (error β k L w) * ·) ?_)
  have hW : graphWeight Prod.fst (torusTarget p) (reduced β p ρ k L w t) =
      fun z => ∏ b, weight β p ρ k L w (t b) z := funext (reduced_weight β p ρ k L w t)
  rw [hW]
  exact Twist.average_prod (H.independent (by omega : w+1 ≤ 8*w))
    (fun _ => Twist.continuous_graphWeight _ _ _) hf
    (fun _ _ _ ha => induced_congr p β ρ _ ha)
    (fun b z v ha => hd b z v fun x hx => ha x (region_mono _ _ _ _ (Nat.zero_le _) hx))

theorem lower [Nonempty K] :
    (∏ b, ∫ a : Circle, conditional ((shell k L (t b) w).image p)
      (weight β p ρ k L w (t b)) (F b) (fun _ => a) ∂XY.uniform) ≤
      Real.exp (error β k L w + error β k L w) *
        average (graphWeight Prod.fst (torusTarget p) (coupling β p ρ)) (fun z => ∏ b, F b z) := by
  have hw := H.pos
  obtain ⟨r,hr⟩ := H.exists_index
  obtain ⟨f,hs,ht,he⟩ := H.inner_trial hK hβ
    (fun e => (H.reduced_le hβ hρ e).trans (coupling_le p hβ hρ hb e))
  have hu := (H.separates hβ hρ).connected_le r f hs ht he
    (H.outer_trial hK hβ (coupling_le p hβ hρ hb) r hr)
    (continuous_finsetProd Finset.univ (fun b _ => hf b))
    (fun z => Finset.prod_nonneg fun b _ => hp b z) (fun z v hv =>
      Finset.prod_congr rfl fun b _ => hd b z v fun x hx => hv x (region_subset _ _ _ _ _ b hx))
  have hW : graphWeight Prod.fst (torusTarget p) (reduced β p ρ k L w t) =
      fun z => ∏ b, weight β p ρ k L w (t b) z := funext (reduced_weight β p ρ k L w t)
  rw [hW,Twist.connected_prod (W := fun b => weight β p ρ k L w (t b))
    (H.independent (by omega : w+1 ≤ 8*w))
    (fun _ => Twist.continuous_graphWeight _ _ _) hf
    (fun _ _ _ ha => induced_congr p β ρ _ ha)
    (fun b z v ha => hd b z v fun x hx => ha x (region_mono _ _ _ _ (Nat.zero_le _) hx))
    (fun _ => Twist.graphWeight_pos _ _ _) r hr] at hu
  simp only [H.interface_inter] at hu
  exact hu

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
