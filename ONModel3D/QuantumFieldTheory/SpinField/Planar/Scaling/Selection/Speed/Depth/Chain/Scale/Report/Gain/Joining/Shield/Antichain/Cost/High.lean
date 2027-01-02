module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Parent

/-! For each future parent retain only the deepest earlier location. New frozen sites from outside every such parent have zero effect on this quantity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ} {x y z q : Site}
    {U V Y Z Q : Finset Site}
local notation "W₀" => (width m : ℝ)

set_option maxHeartbeats 800000

variable {c : ℝ}

def high (m i j : ℕ) (q : Site) (U : Finset Site) :=
  (insert 0 (U.image (depth m i j q))).max' (insert_nonempty _ _)

theorem high_nonneg : 0 ≤ high m i j q U :=
  le_max' _ _ (mem_insert_self _ _)

theorem high_at (h : x ∈ U) : depth m i j q x ≤ high m i j q U :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ h))

theorem high_le (hc : 0 ≤ c) (h : ∀ x ∈ U, depth m i j q x ≤ c) :
    high m i j q U ≤ c := by
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact h x hx

def potential (m i j : ℕ) (Q U : Finset Site) :=
  ∑ q ∈ Q, high m i j q U

theorem potential_empty (m i j : ℕ) (Q : Finset Site) :
    potential m i j Q ∅ = 0 :=
  sum_eq_zero fun _ _ => le_antisymm
    (high_le le_rfl fun _ hx => (notMem_empty _ hx).elim) high_nonneg

theorem potential_mono (hU : U ⊆ V) :
    potential m i j Q U ≤ potential m i j Q V :=
  sum_le_sum fun _ _ => high_le high_nonneg fun _ h => high_at (hU h)

theorem potential_parent (hi : i ≤ j)
    (hv : ∀ x ∈ V, ancestor m (j-i) x ∉ Q) :
    potential m (i+1) j Q ((U ∪ V).image (index 0 m)) ≤ potential m i j Q U := by
  refine sum_le_sum fun q hq => high_le high_nonneg ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine (parent_le (i := i) q x).trans ?_
  rcases mem_union.mp hx with hx|hx
  · exact high_at hx
  have hn : depth m i j q x ≤ 0 :=
    le_of_not_gt fun h => hv x hx ((identifies hi h).symm ▸ hq)
  exact hn.trans high_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
