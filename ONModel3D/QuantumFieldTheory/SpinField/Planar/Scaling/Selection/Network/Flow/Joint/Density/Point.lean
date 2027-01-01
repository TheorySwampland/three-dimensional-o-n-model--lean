module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Observe

/-! Recover the unmasked magnetic point from the complete first-cut decomposition at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Print (Character)
open scoped Classical

namespace Wall

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {O : Family} {g : Sphere} {L : Space J →ₗ[J] J}
    {χ : ℝ → J} (hf : Fit F) (hs : Similar L)
    (hχ : Character χ) (hu : ∀ τ : Spacing, Center L τ (χ τ.val⁻¹))
    [Fintype κ] {b : Book κ} {N : Tuning κ}
    (he : F.ends = b.ends) (p : Slot.Placement F (1/3))
    {Z : Family → J} {D : Module.End J (κ → J)}
    (h : b.Printed L D F Z)

include hf hs hχ hu he p h in
theorem point (ha : Room.Ample F N F.bound) (hc : Room.ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (n : ℕ) :
    χ (F.finer N.soft).val * moment L (Annulus.plain (O,g,c)) =
      χ F.ratio.val^n * Z (F.husk N ((O,g,c),n)) +
      ∑ j ∈ Finset.range n, ∑ i, Annulus.stem F N Z (χ F.ratio.val) (O,g,c) j i *
        D (pointColumn F L (χ (F.finer N.soft).val) c) i := by
  let x := word J (Room.leafAt F N (F.sink n g) c)
  have h₀ := inside_read hf h he p ha hc hp c (word J (Room.leafAt F N (F.sink n g) c)) n
  rw [← reset_leg hf hs hχ hu N hc hp c n,husk hf h ha.margins hc hp c n,h₀,
    mul_add,Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum]
  have ht : χ F.ratio.val^n • (fun k => L (b.rear J (F.sink (j+1) g) k * x)) =
      χ F.ratio.val^(j+1) • pointColumn F L (χ (F.finer N.soft).val) c :=
    funext fun i => rear_leg hf hs hχ hu he p N g hc.power i c n (j+1)
  have hd := congrArg D ht
  rw [map_smul,map_smul] at hd
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun hd i
  simp only [Pi.smul_apply,smul_eq_mul] at hi
  dsimp only [x] at hi
  rw [Annulus.stem,mul_left_comm,hi,mul_left_comm,mul_assoc]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
