module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Boundary
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic

/-! Rotate the chosen face into the time direction, then move the centered
box into the lower corner of the dyadic torus. The map preserves every
oriented bond after permuting the directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Finset PhaseDiagram
open PhaseDiagram.Decay.Radial (rad mem_box_iff natAbs_le_rad)
open QuantumFieldTheory.SpinField.Critical (dyadicReindex)

variable {k R : ℕ}

def swap (k : ℕ) (d : Fin 3) : DyadicTorus k ≃+ DyadicTorus k :=
  dyadicReindex k (Equiv.swap 0 d) 1 (fun _ => .inl rfl)

def center (k R : ℕ) : DyadicTorus k := fun _ => R

def position (k R : ℕ) (d : Fin 3) : Equiv.Perm (DyadicTorus k) :=
  (swap k d).toEquiv.trans (Equiv.addLeft (center k R))

def direction (k R : ℕ) (d : Fin 3) : Equiv.Perm (DyadicTorus k × Fin 3) :=
  Equiv.prodCongr (position k R d) (Equiv.swap 0 d)

theorem position_apply (k R : ℕ) (d : Fin 3) (x : DyadicTorus k) :
    position k R d x = center k R + swap k d x := rfl

theorem swap_apply (d c : Fin 3) (x : DyadicTorus k) :
    swap k d x c = x (Equiv.swap 0 d c) := by simp [swap, dyadicReindex]

theorem swap_step (k : ℕ) (d c : Fin 3) :
    swap k d (dyadicProjection k (Pi.single c 1)) =
      dyadicProjection k (Pi.single (Equiv.swap 0 d c) 1) := by
  rw [dyadicProjection_step, dyadicProjection_step]
  funext l
  rw [swap_apply, Pi.single_apply, Pi.single_apply]
  have ht : Equiv.swap 0 d l = c ↔ l = Equiv.swap 0 d c := by
    constructor <;> intro h <;> simpa using congrArg (Equiv.swap 0 d) h
  simp only [ht]

theorem relabel (k R : ℕ) (d : Fin 3) :
    Board.Relabel Prod.fst (endpoint (k := k)) (position k R d) (direction k R d) := by
  rintro ⟨x,c⟩
  refine .inl ⟨rfl, ?_⟩
  change position k R d x + dyadicProjection k (Pi.single (Equiv.swap 0 d c) 1) =
    position k R d (x + dyadicProjection k (Pi.single c 1))
  rw [position_apply, position_apply, map_add, swap_step, add_assoc]

theorem value_position (hR : 1 ≤ R) (hk : 4*R ≤ 2^(k+2))
    {x : Site} (hx : x ∈ box R) (d c : Fin 3) :
    ((position k R d (dyadicProjection k x) c).val : ℤ) = R + x (Equiv.swap 0 d c) := by
  have hx' := (natAbs_le_rad x (Equiv.swap 0 d c)).trans (mem_box_iff.mp hx)
  rw [position_apply, Pi.add_apply, swap_apply]
  let v := x (Equiv.swap 0 d c)
  change (((R : ZMod (2^(k+2))) + (v : ZMod (2^(k+2)))).val : ℤ) = R + v
  rw [← Int.cast_natCast R, ← Int.cast_add, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by unfold v; omega) (by unfold v; omega)

theorem position_le (hR : 1 ≤ R) (hk : 4*R ≤ 2^(k+2)) (d : Fin 3)
    {z : DyadicTorus k} (hz : z ∈ (block k R).image (position k R d)) (c : Fin 3) :
    (z c).val ≤ 2*R := by
  obtain ⟨_, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hx' := (natAbs_le_rad x (Equiv.swap 0 d c)).trans (mem_box_iff.mp hx)
  have ht := value_position hR hk hx d c
  omega

theorem position_step (hR : 1 ≤ R) (hk : 4*R ≤ 2^(k+2)) (d : Fin 3)
    (e : DyadicTorus k × Fin 3) (he : e.1 ∈ (block k R).image (position k R d)) :
    ((endpoint e 0).val : ℝ) - (e.1 0).val = FixedCenter.Large.uniform e := by
  have hz := position_le hR hk d he 0
  rw [endpoint, FixedCenter.Large.target, Pi.add_apply, dyadicProjection_step,
    Pi.single_apply, FixedCenter.Large.uniform]
  by_cases h : e.2 = 0
  · have h1 : (1 : ZMod (2^(k+2))).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt (show 1 < 2^(k+2) by omega))
    rw [h, ite_eq_left rfl, ite_eq_left rfl, ZMod.val_add_of_lt (by omega), h1]
    push_cast
    ring
  rw [ite_eq_right (Ne.symm h), ite_eq_right h, add_zero, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
