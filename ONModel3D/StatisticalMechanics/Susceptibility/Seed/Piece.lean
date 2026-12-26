module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Move
public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Local

/-! An endpoint on any face gives a patch in the required initial tile.
Only the absolute rise is prescribed, so either face of a given axis works. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Decay.Radial (rad exists_rad mem_box_iff)
open QuantumFieldTheory.SpinField.Critical (preservesBonds_dyadic integral_torusLaw_affine)

variable {N : ℕ+} {k R : ℕ} {z : Site}

theorem rise (hR : 1 ≤ R) (hk : 4*R ≤ 2^(k+2)) (hz : rad z = R)
    {d : Fin 3} (hd : (z d).natAbs = R) :
    |((position k R d (dyadicProjection k z) 0).val : ℝ) -
      (position k R d 0 0).val| = (R : ℝ) := by
  have h1 := value_position hR hk (mem_box_iff.mpr hz.le) d 0
  have h2 := value_position hR hk (show (0 : Site) ∈ box R from mem_box_iff.mpr (by simp)) d 0
  rw [Equiv.swap_apply_left] at h1
  rw [map_zero, Pi.zero_apply, add_zero] at h2
  have he : ((position k R d (dyadicProjection k z) 0).val : ℝ) -
      (position k R d 0 0).val = z d := by
    exact_mod_cast (show ((position k R d (dyadicProjection k z) 0).val : ℤ) -
      (position k R d 0 0).val = z d by rw [h1, h2, add_sub_cancel_left])
  rw [he, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hd]

theorem realize (β : ℝ) (i j : Fin N) (hR : 1 ≤ R) (hk : 4*R ≤ 2^(k+2))
    (hz : rad z = R) :
    ∃ P : Board.Piece k R, Board.Inside P ∧
      Board.average β i j P = expected β i j R (dyadicProjection k z) := by
  obtain ⟨d,hd⟩ := exists_rad z
  have h0 : (0 : DyadicTorus k) ∈ block k R :=
    mem_image.mpr ⟨0, mem_box_iff.mpr (by simp), map_zero _⟩
  have hp : dyadicProjection k z ∈ block k R := mem_image_of_mem _ (mem_box_iff.mpr hz.le)
  let ρ := position k R d
  let P : Board.Piece k R :=
    { sites := (block k R).image ρ
      x := ρ 0
      y := ρ (dyadicProjection k z)
      hx := mem_image_of_mem _ h0
      hy := mem_image_of_mem _ hp
      height := fun y => (y 0).val
      step := fun e he _ => position_step hR hk d e he
      rise := rise hR hk hz (hd.trans hz) }
  refine ⟨P, fun x hx c => (position_le hR hk d hx c).trans_lt (by omega), ?_⟩
  have ht (σ : DyadicTorus k → Spin N) : Board.value β i j P σ =
      read β i j R (dyadicProjection k z) (σ ∘ ρ) :=
    Board.polar_reindex ρ (direction k R d) (relabel k R d) β i j (block k R)
      0 (dyadicProjection k z) σ
  unfold Board.average
  simp only [ht]
  exact integral_torusLaw_affine (dyadicProjection k) (swap k d) (Equiv.swap 0 d).symm
    (preservesBonds_dyadic k (Equiv.swap 0 d) 1 (fun _ => .inl rfl))
    (center k R) β (read β i j R (dyadicProjection k z))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
