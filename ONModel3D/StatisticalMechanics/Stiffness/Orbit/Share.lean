module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Bond
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result

/-! The bonds on one side of the plane `x 0 = 0`, with half weight for the bonds in
the plane. The energy of this side reads only the closed lower side, and the
energies of a configuration and of its mirror image add up to the full energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator flow flow_apply difference)
open Markov (level lower mirror mirror_apply reindex)
open scoped InnerProductSpace

variable {N : ℕ+}


/-- Twice the height of the midpoint of a bond. -/
def bondHeight (e : LatticeBond) : ℤ := 2 * e.1 0 + if e.2 = 0 then 1 else 0

/-- The weight of a bond on the lower side. -/
def share (e : LatticeBond) : ℝ :=
  if bondHeight e < 0 then 1 else if bondHeight e = 0 then 1 / 2 else 0

/-- The mirror image of a bond. -/
def mirrorBond (e : LatticeBond) : LatticeBond :=
  (mirror 0 0 (if e.2 = 0 then target e else e.1), e.2)

theorem mirror_zero (x : Site) : mirror 0 0 x = Function.update x 0 (-x 0) := by
  change Function.update x 0 (2 * 0 - x 0) = _
  rw [mul_zero, zero_sub]

theorem mirror_mirror (x : Site) : mirror 0 0 (mirror 0 0 x) = x := by
  simp [mirror_zero]

theorem target_zero (e : LatticeBond) : target e 0 = e.1 0 + if e.2 = 0 then 1 else 0 := by
  change (e.1 + Pi.single e.2 1 : Site) 0 = _
  rw [Pi.add_apply]
  by_cases h : e.2 = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem target_mirrorBond (e : LatticeBond) :
    target (mirrorBond e) = mirror 0 0 (if e.2 = 0 then e.1 else target e) := by
  obtain ⟨x, i⟩ := e
  change mirror 0 0 (if i = 0 then x + Pi.single i 1 else x) + Pi.single i 1 =
    mirror 0 0 (if i = 0 then x else x + Pi.single i 1)
  funext j
  by_cases h : i = 0
  · subst h
    simp only [ite_true, mirror_zero, Pi.add_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  · simp only [h, ite_false, mirror_zero, Pi.add_apply]
    by_cases hj : j = 0
    · subst hj; simp [Ne.symm h]
    · simp [hj]

theorem mirrorBond_mirrorBond (e : LatticeBond) : mirrorBond (mirrorBond e) = e := by
  refine Prod.ext ?_ rfl
  change mirror 0 0 (if e.2 = 0 then target (mirrorBond e) else (mirrorBond e).1) = e.1
  by_cases h : e.2 = 0
  · rw [ite_eq_left h, target_mirrorBond, ite_eq_left h, mirror_mirror]
  · rw [ite_eq_right h]
    change mirror 0 0 (mirror 0 0 (if e.2 = 0 then target e else e.1)) = e.1
    rw [ite_eq_right h, mirror_mirror]

theorem bondHeight_mirrorBond (e : LatticeBond) : bondHeight (mirrorBond e) = -bondHeight e := by
  have h1 : (mirrorBond e).1 0 = -(if e.2 = 0 then target e else e.1) 0 := by
    change mirror 0 0 _ 0 = _
    rw [mirror_zero, Function.update_self]
  have h2 : (mirrorBond e).2 = e.2 := rfl
  rw [bondHeight, bondHeight, h1, h2]
  by_cases h : e.2 = 0
  · simp only [h, ite_true, target_zero]
    ring
  · simp only [h, ite_false]
    ring

theorem share_add_mirror (e : LatticeBond) : share e + share (mirrorBond e) = 1 := by
  rw [share, share, bondHeight_mirrorBond]
  rcases lt_trichotomy (bondHeight e) 0 with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]
    norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add]

theorem share_nonneg (e : LatticeBond) : 0 ≤ share e := by
  unfold share
  split_ifs <;> norm_num

theorem share_le_one (e : LatticeBond) : share e ≤ 1 := by
  unfold share
  split_ifs <;> norm_num

/-- A bond with positive weight has both ends on the closed lower side. -/
theorem share_lower {e : LatticeBond} (h : share e ≠ 0) :
    e.1 ∈ lower 0 0 ∧ target e ∈ lower 0 0 := by
  have h1 : bondHeight e ≤ 0 := by
    by_contra hn
    refine h ?_
    rw [share, ite_eq_right (by omega), ite_eq_right (by omega)]
  change e.1 0 ≤ 0 ∧ target e 0 ≤ 0
  rw [target_zero]
  unfold bondHeight at h1
  split_ifs at h1 ⊢ <;> constructor <;> omega

theorem bondRead_mirror (B : Generator N) (e : LatticeBond) (σ : SpinConfiguration N) :
    bondRead B 0 (mirrorBond e) σ = bondRead B 0 e (reindex (mirror 0 0) σ) := by
  change ⟪(σ (mirrorBond e).1).val, (σ (target (mirrorBond e))).val⟫_ℝ =
    ⟪(σ (mirror 0 0 e.1)).val, (σ (mirror 0 0 (target e))).val⟫_ℝ
  rw [target_mirrorBond]
  change ⟪(σ (mirror 0 0 (if e.2 = 0 then target e else e.1))).val, _⟫_ℝ = _
  by_cases h : e.2 = 0
  · rw [ite_eq_left h, ite_eq_left h, real_inner_comm]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The energy of the bonds of `I` on the lower side. -/
def halfEnergy (β : ℝ) (I : Finset LatticeBond) : SpinConfiguration N → ℝ := fun σ =>
  ∑ e ∈ I, β * share e * ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ

theorem halfEnergy_eq (B : Generator N) (β : ℝ) (I : Finset LatticeBond) :
    halfEnergy (N := N) β I = bondTotal B 0 I fun e => β * share e := rfl

theorem dependsOn_halfEnergy (β : ℝ) (I : Finset LatticeBond) :
    DependsOn (halfEnergy (N := N) β I) (lower 0 0) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : share e = 0
  · rw [he, mul_zero, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := share_lower he
    rw [h _ h1, h _ h2]

/-- The energies of the two sides add up to the full energy of a mirror
invariant set of bonds. -/
theorem halfEnergy_add_mirror (β : ℝ) {I : Finset LatticeBond}
    (hI : ∀ e ∈ I, mirrorBond e ∈ I) (σ : SpinConfiguration N) :
    halfEnergy β I σ + halfEnergy β I (reindex (mirror 0 0) σ) =
      β * ∑ e ∈ I, ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ := by
  have h1 : halfEnergy β I (reindex (mirror 0 0) σ) =
      ∑ e ∈ I, β * share (mirrorBond e) * ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ := by
    refine Finset.sum_nbij' mirrorBond mirrorBond hI hI (fun e _ => mirrorBond_mirrorBond e)
      (fun e _ => mirrorBond_mirrorBond e) fun e _ => ?_
    rw [mirrorBond_mirrorBond]
    exact congrArg (β * share e * ·) (bondRead_mirror ⟨0, by simp⟩ e σ).symm
  rw [h1, halfEnergy, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul, ← mul_add, share_add_mirror, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
