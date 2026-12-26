module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Support
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Center the patch at a peak of the first test. The second test
has its own positive box. Since it vanishes outside the patch, that
box contributes its full mass even if the two peaks are disjoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling.Collision QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Box (vol vol_pos)

variable {i b : ℕ} {D c : ℝ} {o r : Site} {F : Site → ℝ}

private theorem core_volume (i : ℕ) (r : Site) : vol i ≤ (core i r).card := by
  rw [core, Finset.card_image_of_injective _ (add_left_injective r), Box.region, vol]
  exact_mod_cast (Nat.pow_le_pow_left (show 2^i ≤ 5*2^i/2 by omega) 3).trans
    (cube_le_card_box _)

private theorem patch_volume (i b : ℕ) (o : Site) :
    ((patch i b o).card : ℝ) ≤ (3 * (2:ℝ)^b)^3 * vol i := by
  rw [patch, Finset.card_image_of_injective _ (add_left_injective o), box_card, vol,
    ← mul_pow, mul_assoc, ← pow_add, Nat.add_comm b i]
  have h : 0 < (2:ℕ)^(i+b) := by positivity
  exact_mod_cast Nat.pow_le_pow_left (show 2*2^(i+b)+1 ≤ 3*2^(i+b) by omega) 3

private theorem second_mass (hc : 0 < c) (hn : ∀ x, 0 ≤ F x)
    (hs : ∀ x, x ∉ patch i b o → F x = 0) (hp : ∀ x ∈ core i r, c / vol i ≤ F x) :
    c ≤ ∑ x ∈ patch i b o, F x := by
  have he : core i r ⊆ patch i b o := by
    intro x hx
    by_contra hx'
    exact (div_pos hc (vol_pos i)).not_ge ((hp x hx).trans_eq (hs x hx'))
  have hl := Finset.card_nsmul_le_sum _ _ _ hp
  rw [nsmul_eq_mul] at hl
  refine le_trans ?_ (hl.trans (Finset.sum_le_sum_of_subset_of_nonneg he fun x _ _ => hn x))
  exact (mul_div_cancel₀ c (vol_pos i).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (core_volume i r) (div_pos hc (vol_pos i)).le)

private theorem total_mass (hD : 0 < D) (hf : ∀ x, F x ≤ D / vol i) :
    ∑ x ∈ patch i b o, F x ≤ (3 * (2:ℝ)^b)^3 * D := by
  have hu := Finset.sum_le_card_nsmul (patch i b o) F _ (fun x _ => hf x)
  rw [nsmul_eq_mul] at hu
  refine (hu.trans (mul_le_mul_of_nonneg_right (patch_volume i b o)
    (div_pos hD (vol_pos i)).le)).trans_eq ?_
  rw [mul_assoc, mul_div_cancel₀ D (vol_pos i).ne']

theorem packet (hD : 1 ≤ D) (hb : 2 ≤ b) (hb' : 64*D^2 ≤ (2:ℝ)^b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {i m j : ℕ}, i+m = j → b+10 ≤ m →
      ∀ {u : Spacing}, Width D m u → ∀ {f : Fin 2 → RealTest}, Shape D f →
      ∀ X : Point 2, ∃ o : Site, Located j X o ∧
        Packet i b o c C (weights j (localize f X u)) := by
  have hd := zero_lt_one.trans_le hD
  refine ⟨floor D,(3 * (2:ℝ)^b)^3 * D,floor_pos hD,by positivity,?_⟩
  intro i m j hj hm u hw f hf X
  obtain ⟨p,hp,h₀⟩ := hf.peak 0
  let o := cell (step j) (X + u.val • p)
  have hn (l : Fin 2) (x : Site) : 0 ≤ weights j (localize f X u) l x := by
    rw [weights_localize]
    exact mul_nonneg (pow_nonneg (div_pos (step j).property u.property).le _) (hf.nonneg _ _)
  have hs := support hD hb' hj hw hf hp X
  refine ⟨o,located hD hb' hm hj hw hp X,hn,hs,subset hb i o,
    peak hD hw hj h₀ X,?_,fun l => total_mass hd (cap hD hw hj hf X l)⟩
  obtain ⟨q,_,h₁⟩ := hf.peak 1
  exact second_mass (floor_pos hD) (hn 1) (hs 1) (peak hD hw hj h₁ X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
