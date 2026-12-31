module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack.Definition

/-! Translating an internal bond preserves its coordinate direction. The
same bijection transports the marked paths and the Bernoulli weights,
so the local wall test can be evaluated in the box at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Translate

open ExternalField.Decay (target)
open ShortArm.Flag (Bond bonds conn hit arm)

variable {N : ℕ+} {x y : Site} {A : Finset Bond}

def bond (z : Site) : Bond ≃ Bond :=
  (Equiv.addLeft z).prodCongr (Equiv.refl _)

theorem target_bond (z : Site) (e : Bond) :
    target (bond z e) = z + target e := add_assoc z e.1 _

theorem bonds_move (z : Site) (U : Finset Site) :
    bonds (move z U) = (bonds U).image (bond z) := by
  ext e
  obtain ⟨e,rfl⟩ := (bond z).surjective e
  rw [(bond z).injective.mem_finset_image,Flag.mem_bonds,Flag.mem_bonds,target_bond]
  exact and_congr (mem_move z e.1) (mem_move z _)

theorem conn_add (z : Site) (h : conn A x y) :
    conn (A.image (bond z)) (z+x) (z+y) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    rw [← target_bond]
    exact Flag.conn_edge (Finset.mem_image_of_mem _ he)
  | refl => exact Flag.conn_refl ..
  | symm _ _ _ ih => exact Flag.conn_symm ih
  | trans _ _ _ _ _ ih ig => exact Flag.conn_trans ih ig

theorem conn_move (z : Site) :
    conn (A.image (bond z)) (z+x) (z+y) ↔ conn A x y := by
  refine ⟨fun h => ?_,conn_add z⟩
  have hi : bond (-z) ∘ bond z = id := by
    funext e
    change (-z + (z + e.1),e.2) = e
    rw [neg_add_cancel_left]
  simpa only [Finset.image_image,hi,Finset.image_id,neg_add_cancel_left] using conn_add (-z) h

theorem hit_move (z x : Site) (S : Finset Site) (A : Finset Bond) :
    hit (A.image (bond z)) (z+x) (move z S) ↔ hit A x S := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨v,hv,(conn_move z).mp h⟩
  rintro ⟨y,hy,h⟩
  exact ⟨z+y,(mem_move z y).mpr hy,conn_add z h⟩

theorem arm_move (z x : Site) (S : Finset Site) (A : Finset Bond) :
    arm (z+x) (move z S) (A.image (bond z)) = arm x S A := by
  classical
  exact if_congr (hit_move z x S A) rfl rfl

theorem weight_move (β : ℝ) (z : Site) (B A : Finset Bond) (t : Site → ℝ) :
    Flag.weight β (B.image (bond z)) t (A.image (bond z)) =
      Flag.weight β B (fun x => t (z+x)) A := by
  rw [Flag.weight,Finset.prod_image (bond z).injective.injOn,Flag.weight]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hp : Flag.prob β t (bond z e) = Flag.prob β (fun x => t (z+x)) e := by
    rw [Flag.prob,target_bond]
    rfl
  exact if_congr (bond z).injective.mem_finset_image hp (congrArg (1 - ·) hp)

theorem draw_move (β : ℝ) (z : Site) (U : Finset Site) (t : Site → ℝ) (F : Finset Bond → ℝ) :
    Flag.draw β (bonds (move z U)) t F =
      Flag.draw β (bonds U) (fun x => t (z+x)) (fun A => F (A.image (bond z))) := by
  rw [Flag.draw,bonds_move,Finset.powerset_image,
    Finset.sum_image (Finset.image_injective (bond z).injective).injOn,Flag.draw]
  exact Finset.sum_congr rfl fun A _ => congrArg (· * F _) (weight_move β z _ A t)

theorem localArm_eq (β : ℝ) (a : Fin N) {Λ : Finset Site} {z : Site} {n : ℕ}
    (hi : Cut.cube z n ⊆ Λ) (σ : Pattern N Λ) :
    Flag.draw β (bonds (Cut.cube z n)) (Flag.axis a σ) (Pack.localArm n z) =
      Flag.reach β a n 0 (Cut.take hi σ) := by
  have hc : Cut.cube z n = move z (box n) := by
    rw [move,Finset.map_eq_image]
    rfl
  have hf : (fun A : Finset Bond => arm z (move z (Wire.wall n)) (A.image (bond z))) =
      arm 0 (Wire.wall n) := by
    funext A
    simpa only [add_zero] using arm_move z 0 (Wire.wall n) A
  refine Eq.trans (Flag.draw_congr (G := arm z (move z (Wire.wall n))) fun A hA => ?_) ?_
  · rw [Pack.localArm,Finset.inter_eq_left.mpr hA]
  rw [hc,draw_move,hf,Flag.reach]
  apply Flag.draw_eq_test
  exact fun x => Flag.axis_of_mem a σ (hi (Finset.mem_image_of_mem _ x.property))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Translate
end
