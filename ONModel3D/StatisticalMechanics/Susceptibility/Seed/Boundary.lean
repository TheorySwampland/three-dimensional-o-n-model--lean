module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Exterior
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! Counting the oriented first exits of a projected box. Each exit lifts
to a crossing bond and its interior endpoint has radius exactly R. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Finset PhaseDiagram
open PhaseDiagram.Decay.Radial (rad mem_box_iff natAbs_le_rad)
open QuantumFieldTheory.SpinField.Critical.Cut (crossing mem_crossing)

variable {k R : ℕ} {e : DyadicTorus k × Fin 3}

/-- Projected centered box, before rotation and translation. -/
def block (k R : ℕ) : Finset (DyadicTorus k) :=
  (box R).image (dyadicProjection k)

def edges (k R : ℕ) : Finset (DyadicTorus k × Fin 3) :=
  (crossing (box R)).image fun d => (dyadicProjection k d.1, d.2)

theorem edges_le (k : ℕ) (hR : 1 ≤ R) : ((edges k R).card : ℝ) ≤ 1404 * (R : ℝ) ^ 2 :=
  (Nat.cast_le.mpr card_image_le).trans (Decay.Current.crossing_box_card hR)

abbrev endpoint (e : DyadicTorus k × Fin 3) := FixedCenter.Large.target (dyadicProjection k) e

theorem first (hu : e.1 ∈ block k R) (hv : endpoint e ∉ block k R) :
    e ∈ edges k R ∧ ∃ x, rad x = R ∧ dyadicProjection k x = e.1 := by
  obtain ⟨x, hx, he⟩ := mem_image.mp hu
  have hy : dyadicProjection k (target (x, e.2)) = endpoint e := by
    rw [target, map_add]
    change dyadicProjection k x + _ = _
    rw [he]
    rfl
  have hc : (x, e.2) ∈ crossing (box R) :=
    mem_crossing.mpr (.inl ⟨hx, fun h => hv (mem_image.mpr ⟨_, h, hy⟩)⟩)
  obtain ⟨d, hd⟩ := (Decay.Current.mem_crossing_box hc).2.1
  exact ⟨mem_image.mpr ⟨_, hc, Prod.ext he rfl⟩, x,
    le_antisymm (mem_box_iff.mp hx) (hd.trans (natAbs_le_rad x d)), he⟩

theorem second (hv : endpoint e ∈ block k R) (hu : e.1 ∉ block k R) :
    e ∈ edges k R ∧ ∃ x, rad x = R ∧ dyadicProjection k x = endpoint e := by
  obtain ⟨x, hx, he⟩ := mem_image.mp hv
  let y := x - Pi.single e.2 1
  have hy : dyadicProjection k y = e.1 := by
    change dyadicProjection k x = e.1 + dyadicProjection k (Pi.single e.2 1) at he
    unfold y
    rw [map_sub, he, add_sub_cancel_right]
  have hx' : target (y, e.2) = x := sub_add_cancel _ _
  have hc : (y, e.2) ∈ crossing (box R) :=
    mem_crossing.mpr (.inr ⟨fun h => hu (mem_image.mpr ⟨_, h, hy⟩), hx'.symm ▸ hx⟩)
  obtain ⟨d, hd⟩ := (Decay.Current.mem_crossing_box hc).2.2
  rw [hx'] at hd
  exact ⟨mem_image.mpr ⟨_, hc, Prod.ext hy rfl⟩, x,
    le_antisymm (mem_box_iff.mp hx) (hd.trans (natAbs_le_rad x d)), he⟩

/-- Count only the interior end of a crossing bond, in either orientation. -/
def charge (R : ℕ) (e : DyadicTorus k × Fin 3) (f : DyadicTorus k → ℝ) : ℝ :=
  (if e.1 ∈ block k R ∧ endpoint e ∉ block k R then f e.1 else 0) +
  (if endpoint e ∈ block k R ∧ e.1 ∉ block k R then f (endpoint e) else 0)

theorem charge_le {f : DyadicTorus k → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, rad x = R → f (dyadicProjection k x) ≤ M)
    (e : DyadicTorus k × Fin 3) :
    charge R e f ≤ M ∧ (e ∉ edges k R → charge R e f = 0) := by
  unfold charge
  split_ifs with hu hv hv
  · exact False.elim (hu.2 hv.1)
  · obtain ⟨he, x, hx, he'⟩ := first hu.1 hu.2
    exact ⟨by rw [add_zero, ← he']; exact hf x hx, fun h => (h he).elim⟩
  · obtain ⟨he, x, hx, he'⟩ := second hv.1 hv.2
    exact ⟨by rw [zero_add, ← he']; exact hf x hx, fun h => (h he).elim⟩
  · rw [add_zero]
    exact ⟨hM, fun _ => rfl⟩

theorem sum_charge_le {f : DyadicTorus k → ℝ} {M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hf : ∀ x, rad x = R → f (dyadicProjection k x) ≤ M) :
    (∑ e, charge R e f) ≤ 1404 * (R : ℝ) ^ 2 * M := by
  rw [← sum_subset (subset_univ (edges k R)) (fun e _ => (charge_le hM hf e).2)]
  have h := sum_le_card_nsmul (edges k R) (fun e => charge R e f) M fun e _ =>
    (charge_le hM hf e).1
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (edges_le k hR) hM)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
