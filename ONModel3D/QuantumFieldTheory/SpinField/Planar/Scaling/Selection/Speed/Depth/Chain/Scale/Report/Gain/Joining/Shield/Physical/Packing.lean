module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Screening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Directory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The archive counts the entire last part of a probe tree at
once. The bound depends only on the screening radius, arity and
number of additional generations, even for probes at the restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Layer (Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size size_pos size_later size_strict directory Archive)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

namespace Physical

variable {T : Type} {m n k K N ℓ d r₀ : ℕ} {R c : ℝ} {L : Experiment.Layout m}
    {M : Layout T} {q : T → Spot L n} {G : Shield.Lattice.Mesh T R K}
    {p : ScaleMap G c r₀} {Z : Finset Site}
    (g : Room q G p M)

def slots (m d : ℕ) (R : ℝ) := Archive.fee ((R*(width m:ℝ)^d)⁻¹) 256

def band (q : Spot L n) (d : ℕ) :=
  q.tree.filter fun x => L.level (source q.home) ≤ L.level x + d

variable (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, G.side i = size m ℓ N (L.level (source (q i).home)))

include g hm hx hs in
theorem band_count (i : T) (d : ℕ) : (band (q i) d).card ≤ slots m d R := by
  have hR := zero_lt_one.trans_le G.large
  have hw : 0 < (width m:ℝ) := by exact_mod_cast width_pos _
  refine (directory L ℓ N hm).bound (z := G.center i) (by positivity)
    le_rfl (G.width_pos i) _ ?_
  intro x h
  obtain ⟨ht,hh⟩ := mem_filter.mp h
  have he := (size_strict (ℓ := ℓ) (N := N) hm).monotone hh
  rw [size_later] at he
  have hu := (size_strict (ℓ := ℓ) (N := N) hm).monotone (g.inside i x ht)
  have hc := g.tree i x ht
  rw [hx] at hc
  have hr : G.side i ≤ G.width i := le_mul_of_one_le_left (G.positive i).le G.large
  change (R*(width m:ℝ)^d)⁻¹*G.width i ≤ size m ℓ N (L.level x) ∧
    size m ℓ N (L.level x) ≤ 256*G.width i ∧
    dist (G.center i) (point L ℓ N x) ≤ 60*G.width i + size m ℓ N (L.level x)
  rw [← hs] at he hu
  refine ⟨?_,hu.trans (hr.trans (le_mul_of_one_le_left (G.width_pos i).le (by norm_num))),?_⟩
  · rw [inv_mul_le_iff₀ (by positivity),mul_assoc,mul_comm ((width m:ℝ)^d)]
    exact mul_le_mul_of_nonneg_left he hR.le
  linarith only [hc,G.width_pos i,size_pos m ℓ N (L.level x)]

include g hm hx hs in
theorem price_count (hl : L.Separate) (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (i : T) (ha : (q i).Above (L.level (source (q i).home) - d))
    (he : L.level (source (q i).home) ≤ k + 2 + d) :
    (univ.filter fun z => ¬ Disjoint ((shadows h).sites z) (q i).tree).card ≤
      2*slots m d R := by
  have hc := band_count g hm hx hs i d
  refine (charge_count h hl (q i)).trans ?_
  rw [two_mul]
  refine Nat.add_le_add ((card_le_card ?_).trans hc) ((card_le_card ?_).trans hc)
  · intro x hx
    have := ha.mothers x hx
    exact mem_filter.mpr ⟨(q i).contains hx,by omega⟩
  intro x hx
  obtain ⟨ht,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ht,by omega⟩

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
