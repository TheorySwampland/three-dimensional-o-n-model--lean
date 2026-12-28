module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sector

/-!
# A complete opposite grid in each cut

Every report under comparison is a genuine ordinary row of the
global design. The endpoint sets may be arbitrary subsets of the
indicated windows, including the outer wall of the initial cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior


open scoped Classical

variable {ν : Grid.Law} {W : Grid.Window} {d a P : ℝ} {k : ℕ}

private theorem family_layout (N : Nets) (hc : N.Comparable)
    {r : ℕ} (hr : 6 * N.reach ≤ r) {ω : Nets.Sample} {i t : Nets.Label}
    (ha : N.anchor ω t = 0) (hi : i ∈ N.cut ω t) (S : Finset Nets.Label)
    (hs : N.Complete ω (!t.1) i S) (δ : ℝ) (hδ : δ ≤ 1) :
    Layout N W ν r ω (!t.1) (fun j : ↥S => j.val) Finset.univ
      (N.family W ν r ω t (!t.1) S).signal (N.anchor ω i) (δ * N.width) := by
  have he : 40 * (δ * N.width) ≤ 40 * N.width :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith [N.width_four]) hδ)
      (by norm_num)
  refine ⟨hc,?_,Subtype.val_injective.injOn,?_,
    (N.family W ν r ω t (!t.1) S).measurable_signal,?_,?_,?_⟩
  · intro x hx
    have h₀ : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
    have hd : x - N.anchor ω i ∈ box N.reach := by
      rw [mem_box_norm]
      linarith [N.width_four]
    have hu := Displacement.add_mem hd (N.affected_anchor ha hi)
    rw [sub_add_cancel] at hu
    exact Critical.Cut.box_subset (by omega) hu
  · intro u hu x hx hx'
    have ho : u ∈ S := hs u (N.meets_cut hx (show x ∈ N.region ω i 40 from hx'.trans he)) hu
    exact ⟨⟨u,ho⟩,Finset.mem_univ _,rfl⟩
  · intro x u hu
    rw [kept,ite_eq_left hu]
    rfl
  · rw [Finset.card_univ]
    omega
  · exact fun i hi => False.elim (hi (Finset.mem_univ i))

theorem Uniform.sector (h : Uniform ν W k d a P) : Nets.SectorBound ν W k d a P 3 := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  refine ⟨ℓ₀,M₀,?_⟩
  intro M hM N hk hd hc hℓ hx r hr ω t ha i hi S _ hs δ hδ A B hA hB
  have ha' : 0 ≤ N.width := by linarith [N.width_four]
  have hp := N.length_pos (!t.1)
  have hl := (le_div_iff₀ hp).mp (hx (!t.1)).1
  have hu := (div_le_iff₀ hp).mp (hx (!t.1)).2
  have hb : M * N.length (!t.1) / 131072 ≤ δ * N.width := by
    linarith only [hl,mul_le_mul_of_nonneg_right hδ.1 ha']
  have he := mul_le_of_le_one_left ha' hδ.2
  refine h M hM N hk hd r ω (!t.1) (hℓ _) _ _ _ _ _ hb (he.trans hu)
    (family_layout N hc hr ha hi S hs δ hδ.2) A B ?_ ?_
  · intro x hx
    have hy := (Finset.mem_filter.mp (hA hx)).2
    change ‖x - N.anchor ω i‖ ≤ 3 * δ * N.width at hy
    exact hy.trans_eq (mul_assoc ..)
  · intro x hx
    have hy := (Finset.mem_filter.mp (hB hx)).2
    simp only [Bool.false_eq_true,ite_false] at hy
    change ¬ ‖x - N.anchor ω i‖ ≤ 40 * δ * N.width at hy
    exact (mul_assoc ..).symm.trans_lt (lt_of_not_ge hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
