module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Freeze
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Choose common finite magnetic windows for all sampled centers.
They contain the physical three-neighborhood of each center and
stay in a fixed bounded physical region at every mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {b : Spacing} {a : ℕ → Spacing}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {M P R : ℝ}
    {Z Y : Finset Site} {q : Site → ℝ}

structure Supports (b : Spacing) (R : ℝ) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (Z Y : Finset Site) : Prop where
  tensor : ∀ x ∉ Z, A (position b x) = 0
  spin : ∀ i y, y ∉ Y → f i (position b y) = 0
  covers : ∀ x ∈ Z, Covers b x Y
  origin : ∀ y ∈ Y, b.val * ‖y - 0‖ ≤ R
  center : ∀ x ∈ Z, ∀ y ∈ Y, b.val * ‖y - x‖ ≤ R

theorem compact_bound (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∃ P : ℝ, 0 < P ∧ (∀ x, A x ≠ 0 → ‖x‖ ≤ P) ∧
      ∀ i x, f i x ≠ 0 → ‖x‖ ≤ P := by
  have hc := (hA.1.union (isCompact_iUnion (fun i => hf i))).isBounded
  obtain ⟨P, hp, h⟩ := hc.exists_pos_norm_le
  refine ⟨P, hp, fun x hx => h x (Or.inl (subset_tsupport A hx)), fun i x hx => ?_⟩
  exact h x (Or.inr (Set.mem_iUnion.mpr ⟨i, subset_tsupport (f i) hx⟩))

theorem exists_supports (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∀ᶠ R : ℝ in atTop, ∀ b : Spacing, b.val ≤ 1 → ∃ Z Y, Supports b R f A Z Y := by
  classical
  obtain ⟨P, hp, ht, hs⟩ := compact_bound hf hA
  filter_upwards [eventually_ge_atTop (2 * P + 4)] with R hR
  intro b hb
  let Z := (finite_position_support b hA.1).toFinset
  let Y := box ⌈(P + 3) / b.val⌉₊
  have hm (x : Site) (hx : x ∈ Z) : b.val * ‖x‖ ≤ P := by
    have he : ‖position b x‖ = b.val * ‖x‖ := norm_sample_site b x
    exact he.symm.trans_le (ht _ ((finite_position_support b hA.1).mem_toFinset.mp hx))
  have hin (y : Site) (hy : b.val * ‖y‖ ≤ P + 3) : y ∈ Y :=
    mem_box_norm.mpr (((le_div_iff₀' b.property).mpr hy).trans (Nat.le_ceil _))
  have hout (y : Site) (hy : y ∈ Y) : b.val * ‖y‖ ≤ P + 4 := by
    have h := (mem_box_norm.mp hy).trans_lt (Nat.ceil_lt_add_one
      (div_nonneg (by positivity : 0 ≤ P + 3) b.property.le))
    have hh := mul_lt_mul_of_pos_left h b.property
    rw [mul_add, mul_div_cancel₀ _ b.property.ne', mul_one] at hh
    linarith only [hh, hb]
  refine ⟨Z, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact hx ((finite_position_support b hA.1).mem_toFinset.mpr hn)
  · intro i y hy
    by_contra hn
    have he : ‖position b y‖ = b.val * ‖y‖ := norm_sample_site b y
    exact hy (hin y (he.symm.trans_le ((hs i _ hn).trans (by linarith))))
  · intro x hx y hy
    have h' := mul_le_mul_of_nonneg_left (norm_add_le (y - x) x) b.property.le
    rw [sub_add_cancel] at h'
    exact hin y (by linarith only [h', hy, hm x hx])
  · intro y hy
    rw [sub_zero]
    linarith only [hout y hy, hR, hp]
  · intro x hx y hy
    have h := mul_le_mul_of_nonneg_left (norm_sub_le y x) b.property.le
    linarith only [h, hout y hy, hm x hx, hR]

theorem Supports.region (h : Supports b R f A Z Y) {x : Site} (hx : x ∈ Z) :
    Region b R x (fun _ : Fin n => Y) := fun _ y => h.center x hx y

theorem Supports.packetData {f : Fin (n+1) → SpinTest 2}
    (h : Supports b R f A Z Y) (hf : TestBound f M) (l : Fin (n+1) → Fin 2) (i : Fin (n+1)) :
    PacketData b R M Z (fun _ => Y) (otherWeight b f l i) :=
  ⟨hf.pos, fun _ _ _ => hf.size _ _ _, fun _ y => h.origin y, fun x hx _ y => h.center x hx y⟩

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
