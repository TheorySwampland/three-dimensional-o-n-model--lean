module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge.Count
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Price.Result
import Mathlib.Tactic

/-! Pay for the contacts twice, first in the numerator and then in
the normalizing mass. The size of the disjoint family is selected
after the exterior record is fixed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge

open Filter ExternalField
open ShortArm.Flag (Bond)
open Cut (mass outer contacts count strip)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)

variable {N : ℕ+} {β h p : ℝ} {a j : Fin N} {R r n : ℕ}
  {w : Profile N} {D : Finset Bond}

theorem price (hβ : 0 ≤ β) (haj : a ≠ j) (hf : Cut.Free β a j h) (he : Cut.Exchange β a)
    (hs : Many.Small β a j h n p) (hp : 0 ≤ p)
    (hn : n ≤ r) (hr : r < R) (hw : ∀ x, rad x < R → w x = axial j h x)
    (hD : D ⊆ outer (box R) (box r)) (k : ℕ) :
    let B := outer (box R) (box r)
    let c := Real.exp (12 * β * contacts R r D)
    let y := ((box (r-n)).card : ℝ)
    mass β a (box R) w B D (test β a r (count r (r-n))) ≤
      ((((box (2*n)).card * k : ℕ) : ℝ) + y*c*(y^(k+1)*p^(k+1))*c) *
        mass β a (box R) w B D (fun _ => 1) := by
  have hx x (h : rad x < R) : w x a = 0 := by rw [hw x h]; simp [axial,haj]
  have hi : box r ⊆ box R := fun _ h => mem_box_iff.mpr ((mem_box_iff.mp h).trans hr.le)
  have hw' x (hmx : x ∈ box r) : strip a w x = axial j h x := by
    have hm := (mem_box_iff.mp hmx).trans_lt hr
    rw [← hw x hm]
    funext i
    by_cases ha : i = a
    · subst i
      simp [strip,hx x hm]
    simp [strip,ha]
  obtain ⟨ψ,hψ,hc⟩ := he R r hr w hx D hD
  have h₁ := (hc (test β a r (Pack.bad n r k)) (continuous ..) (inside β a (box R) r _)
    (fun σ => Flag.draw_nonneg hβ fun _ _ => by unfold Pack.bad; split <;> norm_num)).1
  have h₂ := Many.bound hβ hf hs hp hn hi (w := strip a w) (by simp [strip])
    hw' hψ hD k
  have h₃ := (hc (fun _ => 1) continuous_const (fun _ _ _ => rfl) (fun _ => zero_le_one)).2
  simp only [mul_one] at h₃
  dsimp only
  refine (truncate hβ k).trans ?_
  rw [add_mul]
  refine add_le_add le_rfl (le_trans
    (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_left h₃ (by positivity))) (Real.exp_pos _).le))
        (Nat.cast_nonneg _)) ?_)
  exact le_of_eq (by ring)

theorem conditional (hβ : 0 ≤ β) (haj : a ≠ j) (hf : Cut.Free β a j h)
    (he : Cut.Exchange β a) (ht : Transfer.Reach β a j h) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Profile N, (∀ x, rad x < n^8 → w x = axial j h x) →
      ∀ r : ℕ, n ≤ r → r < n^8 → ∀ D ⊆ outer (box (n^8)) (box r),
      let B := outer (box (n^8)) (box r)
      mass β a (box (n^8)) w B D (test β a r (count r (r-n))) ≤
        (((box (2*n)).card:ℝ)*24*β*contacts (n^8) r D + 1/(n:ℝ)^2) *
          mass β a (box (n^8)) w B D (fun _ => 1) := by
  filter_upwards [Many.small ht 100,Price.bound hβ] with n hs hp w hw r hn hr D hD
  obtain ⟨k,hk⟩ := hp r hr.le (contacts (n^8) r D)
  exact (price hβ haj hf he hs (by positivity) hn hr hw hD k).trans
    (mul_le_mul_of_nonneg_right hk (Cut.mass_nonneg hβ fun _ => zero_le_one))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge
