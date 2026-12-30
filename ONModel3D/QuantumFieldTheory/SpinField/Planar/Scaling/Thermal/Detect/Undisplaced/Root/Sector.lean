module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Deduced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conditional
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sector

/-! Sector separation of the nets with lengths in a given set. The lengths
stay below a fixed part of the correlation length of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open MeasureTheory Critical NonGaussian Filter StatisticalMechanics

/-- Separation of the sectors at one depth, for all nets of one design
with both lengths in the set V. -/
def SectorOn (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ) (V : Set ℝ) (M E : ℝ) : Prop :=
  ∀ P : Nets, P.k = k → P.D = d → P.Comparable →
    (∀ b, P.length b ∈ V) → (∀ b, M / 2 ≤ P.depth b ∧ P.depth b ≤ 4 * M) →
    ∀ r : ℕ, 6 * P.reach ≤ r → ∀ ω i, P.anchor ω i = 0 →
      P.SectorTV W ν r ω i E

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {V : Set ℝ} {M L E A : ℝ} {n m : ℕ} {h : ℕ → ℝ}

theorem single_on (hb : SectorOn ν W N.k N.D V M E)
    (hℓ : N.length b ∈ V) (hL : 65536 ≤ L) (hle : L ≤ N.depth b)
    (hR : N.depth b ≤ 5 * L) (hM : M / 2 ≤ L) (hu : L ≤ 4 * M) :
    N.SingleBudget W ν b L E := by
  have h₁ : 1 ≤ L := by linarith
  refine N.singleBudget W hL hle (N.singleTV_of_sector W hL hle hR ?_)
  intro P x g
  refine hb P rfl rfl (N.equalMesh_comparable b h₁) (fun _ => hℓ) ?_
    (6 * N.reach) (Nat.mul_le_mul_left _ (N.equalMesh_reach b h₁ hle))
    _ _ (N.equalMesh_anchor b h₁ x g)
  intro t
  change M / 2 ≤ (N.equalMesh b h₁).depth t ∧ (N.equalMesh b h₁).depth t ≤ 4 * M
  rw [N.equalMesh_depth]
  exact ⟨hM,hu⟩

theorem both_on (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    (hsep : SectorOn ν W N.k N.D V (Mesh.depth A (h m)) E)
    (hℓ : ∀ b, N.length b ∈ V) (hn : 65536 ≤ Mesh.depth A (h n))
    (hr : Mesh.depth A (h m) ≤ 5/4 * Mesh.depth A (h n)) :
    N.SingleBudget W ν false (Mesh.depth A (h n)) E ∧
      N.SingleBudget W ν true (Mesh.depth A (h m)) E := by
  have he := hs.adjacent.depth_le hA
  have hm := hn.trans he
  refine ⟨single_on N W hsep (hℓ false) hn (he.trans (hs.depth_lower hA false))
    ?_ ?_ ?_,single_on N W hsep (hℓ true) hm (hs.depth_lower hA true) ?_ ?_ ?_⟩
  · linarith only [hr,hs.depth_upper hA false]
  · linarith only [hr,hn]
  · linarith only [he,hn]
  · linarith only [hm,hs.depth_upper hA true]
  · linarith only [hm]
  · linarith only [hm]

/-- The changes at a displacement beyond the reach vanish. -/
theorem changes_outside (p : Part) (b : Bool) (ω : Sample) {u : Site}
    (hu : u ∉ box N.reach) : N.changes W ν p b ω u = 0 := by
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun i hi => ?_
  refine ite_eq_right fun ha => hu ?_
  have hk' : N.anchor ω k = 0 :=
    (N.mem_labels ω 0 k).mp (Finset.mem_filter.mp hk).1
  have hi' : N.anchor ω i = -u :=
    (N.mem_labels ω (-u) i).mp hi
  have h := N.near (N.mem_cut.mp (Finset.mem_filter.mp ha).1)
  rwa [hk',hi',zero_sub,neg_neg] at h

theorem total_changes (p : Part) (b : Bool) (ω : Sample) {r : ℕ} (hr : N.reach ≤ r) :
    total r (N.changes W ν p b ω) = total N.reach (N.changes W ν p b ω) :=
  (Finset.sum_subset (Cut.box_subset hr) fun _ _ hu => changes_outside N W p b ω hu).symm

theorem total_difference_eq (p : Part) {r : ℕ} (hr : N.reach ≤ r) :
    total r (N.difference W ν p) = total N.reach (N.difference W ν p) := by
  refine (Finset.sum_subset (Cut.box_subset hr) fun u _ hu => ?_).symm
  have hz (b) : N.restored W ν p b u = 0 := by
    funext σ
    simp only [restored,restore,changes_outside N W p b _ hu]
    change N.intensity b * (∫ _, (0:ℝ) ∂(N.palmLaw b).toMeasure) = 0
    rw [integral_zero,mul_zero]
  rw [difference,Pi.sub_apply,hz,hz,sub_zero]

open scoped Classical in
/-- The exponential separation of far regions gives the sector bound. -/
theorem sector_of_uniform {k : ℕ} {d a P θ : ℝ} (h : Block.Uniform W k d a P θ) :
    ∃ ℓ₀ M₀ : ℝ, ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ M : ℝ, M₀ ≤ M →
      SectorOn ν W k d {ℓ | ℓ₀ ≤ ℓ ∧ ℓ * Thermal.m β ≤ θ} M
        (P * M ^ (3:ℝ) * Real.exp (-(a * M))) := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  refine ⟨ℓ₀,M₀,?_⟩
  intro β ν hν M hM N hk hd hc hℓ hx r hr ω t ha i hi S _ hs δ hδ A B hA hB
  have ha' : 0 ≤ N.width := by linarith [N.width_four]
  have hp := N.length_pos (!t.1)
  have hl := (le_div_iff₀ hp).mp (hx (!t.1)).1
  have hu := (div_le_iff₀ hp).mp (hx (!t.1)).2
  have hb : M * N.length (!t.1) / 131072 ≤ δ * N.width := by
    linarith only [hl,mul_le_mul_of_nonneg_right hδ.1 ha']
  have he := mul_le_of_le_one_left ha' hδ.2
  refine h β ν hν M hM N hk hd r ω (!t.1) (hℓ _).1 (hℓ _).2 _ _ _ _ _ hb (he.trans hu)
    (Stress.Fixed.Construction.Mesh.Root.Block.family_layout N hc hr ha hi S hs δ hδ.2) A B ?_ ?_
  · intro x hx
    have hy := (Finset.mem_filter.mp (hA hx)).2
    change ‖x - N.anchor ω i‖ ≤ 3 * δ * N.width at hy
    exact hy.trans_eq (mul_assoc ..)
  · intro x hx
    have hy := (Finset.mem_filter.mp (hB hx)).2
    simp only [Bool.false_eq_true,ite_false] at hy
    change ¬ ‖x - N.anchor ω i‖ ≤ 40 * δ * N.width at hy
    exact (mul_assoc ..).symm.trans_lt (lt_of_not_ge hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
