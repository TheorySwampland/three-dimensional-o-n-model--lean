module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Balance

/-! The clipping and shrink factors are the two shares for a ring and a distant hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical (Spacing)
open MeasureTheory
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (u v)
open Limit (balance)

variable (β : ℕ → Length.Band)

private theorem ring_eq (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (p : Index) (w : Law.Words p) :
    v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a (X ∪ Z)ᶜ p) w =
      u (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p) w := by
  have h : ∀ (A : Finset Equator.Plane.Bit) (hA : A ⊆ Patch.total p), A = Law.bits a Z p →
      Hole.Assembly.single (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) hA w =
        Hole.Assembly.single (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p) w := by
    rintro A hA rfl
    rfl
  refine h _ _ (Finset.ext fun k => ?_)
  simp only [Finset.mem_sdiff, Finset.mem_union, Law.mem_bits, Set.mem_compl_iff, Set.mem_union]
  constructor
  · rintro ⟨hk, hn⟩
    by_contra hz
    exact hn (by
      by_cases hx : Contact.planePosition (a p.1) k.1 ∈ X
      · exact .inl ⟨hk, hx⟩
      · exact .inr ⟨hk, fun h => h.elim hx fun h => hz ⟨hk, h⟩⟩)
  · rintro ⟨hk, hz⟩
    exact ⟨hk, fun h => h.elim (fun h => Set.disjoint_left.mp hd h.2 hz) fun h => h.2 (.inr hz)⟩

theorem clip_balance (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (Y : Set ℂ) :
    clip β a X Z Y = balance β a X (X ∪ Z)ᶜ Y := by
  funext p w
  rw [balance, ring_eq β a hd]
  rfl

theorem shrink_balance (a : ℕ → Spacing) {X Z : Set ℂ} (hd : Disjoint X Z) (Y : Set ℂ) :
    shrink β a X Z Y = balance β a X Y (X ∪ Z)ᶜ := by
  funext p w
  rw [balance, ring_eq β a hd, add_comm]
  rfl

private theorem v_fixed (a : ℕ → Spacing) {X Y Q : Set ℂ} (hd : Disjoint X Y) (hQ : Y ⊆ Q) (p : Index)
    {x y : Law.Words p} (h : rest (Law.bits a Y p) x = rest (Law.bits a Y p) y) :
    v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Q p) x =
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Q p) y := by
  refine Hole.Assembly.single_fixed (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) Finset.sdiff_subset ?_ h
  refine Finset.disjoint_union_right.mpr ⟨(Law.bits_disjoint a X Y p hd).symm, ?_⟩
  refine Finset.disjoint_left.mpr fun k hk hk' => (Finset.mem_sdiff.mp hk').2 (Finset.mem_union_right _ ?_)
  exact (Law.mem_bits a Q p k).mpr ⟨((Law.mem_bits a Y p k).mp hk).1, hQ ((Law.mem_bits a Y p k).mp hk).2⟩

theorem balance_outside (V : Ultrafilter Index) (a : ℕ → Spacing) {X Y Q Q' : Set ℂ} (hd : Disjoint X Y)
    (hQ : Y ⊆ Q) (hQ' : Y ⊆ Q') : Law.Outside V a Y (balance β a X Q Q') :=
  .of_forall fun p x y h => by rw [balance, balance, v_fixed β a hd hQ p h, v_fixed β a hd hQ' p h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
