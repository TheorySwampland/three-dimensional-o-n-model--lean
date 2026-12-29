module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.On
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! Operators supported on a moving region form a submonoid on the
full Hilbert ultraproduct. The support can be enlarged by inclusions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Loop.Time.Light Matrix UniqueCFT.Entropy
open scoped Kronecker

section Coordinate

variable {α : Type*} [DecidableEq α] {s D : Finset α}
local notation "Bits" => UniqueCFT.Entropy.Pattern

theorem onRegion_one (hs : s ⊆ D) : Wave.onRegion hs (1 : Matrix (Bits s) (Bits s) ℂ) = 1 := by
  have h : s ∪ (∅ : Finset α) ⊆ D := by simpa only [Finset.union_empty] using hs
  rw [← Wave.permute_west disjoint_bot_right h hs]
  simp only [Wave.west,Wave.rows,one_kronecker_one,map_one]

theorem onRegion_mul (hs : s ⊆ D) (x y : Matrix (Bits s) (Bits s) ℂ) :
    Wave.onRegion hs (x*y) = Wave.onRegion hs x * Wave.onRegion hs y := by
  have h : s ∪ (∅ : Finset α) ⊆ D := by simpa only [Finset.union_empty] using hs
  simp_rw [← Wave.permute_west disjoint_bot_right h hs]
  simp only [Wave.west,Wave.rows,← map_mul,← mul_kronecker_mul,Matrix.one_mul]

end Coordinate

private def oneFamily : Ultra.operators Wave.Layer :=
  ⟨fun _ => 1,⟨1,fun _ => ContinuousLinearMap.norm_id_le⟩⟩

private def multiplyFamily (X Y : Ultra.operators Wave.Layer) : Ultra.operators Wave.Layer :=
  ⟨fun p => X.val p * Y.val p,by
    obtain ⟨c,hc⟩ := X.property
    obtain ⟨d,hd⟩ := Y.property
    exact ⟨c*d,fun p => (norm_mul_le _ _).trans
      (mul_le_mul (hc p) (hd p) (norm_nonneg _) ((norm_nonneg _).trans (hc p)))⟩⟩

/-- The ultraproduct operators represented by bounded families
supported on the patch. -/
def region (V : Ultrafilter Index) (A : Patch)
    (h : ∀ᶠ p in V, A.bits p ⊆ Patch.total p) :
    Submonoid (Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) where
  carrier := {T | ∃ X : Ultra.operators Wave.Layer, Wave.On V A X ∧ Ultra.operator V X = T}
  one_mem' := by
    refine ⟨oneFamily,?_,Ultra.operator_one (A := oneFamily) V (.of_forall fun _ => rfl)⟩
    filter_upwards [h] with p hp
    exact ⟨hp,1,(onRegion_one hp).symm⟩
  mul_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    refine ⟨multiplyFamily X Y,?_,
      Ultra.operator_mul (A := X) (B := Y) (C := multiplyFamily X Y) V (.of_forall fun _ => rfl)⟩
    filter_upwards [hX,hY] with p hp hq
    obtain ⟨hs,x,hx⟩ := hp
    obtain ⟨_,y,hy⟩ := hq
    refine ⟨hs,x*y,?_⟩
    change X.val p * Y.val p = Wave.onRegion hs (x*y)
    rw [onRegion_mul,hx,hy]

variable {V : Ultrafilter Index} {A B : Patch}

theorem mem_region {h : ∀ᶠ p in V, A.bits p ⊆ Patch.total p}
    {T : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer} :
    T ∈ region V A h ↔ ∃ X : Ultra.operators Wave.Layer, Wave.On V A X ∧ Ultra.operator V X = T :=
  Iff.rfl

theorem region_mono {hA : ∀ᶠ p in V, A.bits p ⊆ Patch.total p}
    {hB : ∀ᶠ p in V, B.bits p ⊆ Patch.total p}
    (h : ∀ᶠ p in V, A.bits p ⊆ B.bits p) : region V A hA ≤ region V B hB := by
  rintro T ⟨X,hX,rfl⟩
  exact ⟨X,hX.mono h hB,rfl⟩

theorem region_commute {hA : ∀ᶠ p in V, A.bits p ⊆ Patch.total p}
    {hB : ∀ᶠ p in V, B.bits p ⊆ Patch.total p}
    (h : ∀ᶠ p in V, Disjoint (A.bits p) (B.bits p))
    {S T : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hS : S ∈ region V A hA) (hT : T ∈ region V B hB) : Commute S T := by
  obtain ⟨X,hX,rfl⟩ := hS
  obtain ⟨Y,hY,rfl⟩ := hT
  exact Ultra.operator_commute V (hX.commute hY h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
