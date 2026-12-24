module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Share

/-! Rotation angles folded at the plane. The folded angles are mirror invariant and
agree with the original ones on the closed lower side, so both rotations move
readings of this side in the same way. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator flow flow_apply difference)
open Markov (level lower mirror mirror_apply reindex)
open scoped InnerProductSpace

variable {N : ℕ+} {B : Generator N} {a b : Site →₀ ℝ}


/-- The site of the closed lower side with the same or the mirror position. -/
def foldSite (x : Site) : Site := if x 0 ≤ 0 then x else mirror 0 0 x

theorem foldSite_lower {x : Site} (hx : x ∈ lower 0 0) : foldSite x = x := ite_eq_left hx

theorem mirror_coordinate (x : Site) : mirror 0 0 x 0 = -x 0 := by
  rw [mirror_zero, Function.update_self]

theorem foldSite_mirror (x : Site) : foldSite (mirror 0 0 x) = foldSite x := by
  unfold foldSite
  rw [mirror_coordinate, mirror_mirror]
  rcases lt_trichotomy (x 0) 0 with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), mirror_zero, h, neg_zero, ← h, Function.update_eq_self]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- The angles read at the folded sites. -/
def foldAngle (a : Site →₀ ℝ) : Site →₀ ℝ :=
  Finsupp.onFinset (a.support ∪ a.support.image (mirror 0 0)) (fun x => a (foldSite x)) fun x hx => by
    have h1 : foldSite x ∈ a.support := Finsupp.mem_support_iff.mpr hx
    rw [Finset.mem_union, Finset.mem_image]
    unfold foldSite at h1
    split_ifs at h1 with h
    · exact Or.inl h1
    · exact Or.inr ⟨_, h1, mirror_mirror x⟩

theorem foldAngle_apply (a : Site →₀ ℝ) (x : Site) : foldAngle a x = a (foldSite x) := rfl

theorem foldAngle_mirror (a : Site →₀ ℝ) (x : Site) : foldAngle a (mirror 0 0 x) = foldAngle a x := by
  rw [foldAngle_apply, foldAngle_apply, foldSite_mirror]

/-- Rotations with equal angles on a set of sites agree on its readings. -/
theorem move_congr {U : Set Site} (h : ∀ x ∈ U, a x = b x) {F : SpinConfiguration N → ℝ}
    (hF : DependsOn F U) (t : ℝ) (σ : SpinConfiguration N) :
    F ((rotation B a).move t σ) = F ((rotation B b).move t σ) := by
  refine hF fun x hx => Subtype.ext ?_
  change (flow B a t σ x).val = (flow B b t σ x).val
  rw [flow_apply, flow_apply, h x hx]

theorem move_foldAngle {F : SpinConfiguration N → ℝ} (hF : DependsOn F (lower 0 0)) (t : ℝ)
    (σ : SpinConfiguration N) :
    F ((rotation B a).move t σ) = F ((rotation B (foldAngle a)).move t σ) :=
  move_congr (fun x hx => by rw [foldAngle_apply, foldSite_lower hx]) hF t σ

/-- Rotations by mirror invariant angles commute with the mirror. -/
theorem move_mirror (h : ∀ x, a (mirror 0 0 x) = a x) (t : ℝ) (σ : SpinConfiguration N) :
    reindex (mirror 0 0) ((rotation B a).move t σ) =
      (rotation B a).move t (reindex (mirror 0 0) σ) := by
  funext x
  refine Subtype.ext ?_
  change (flow B a t σ (mirror 0 0 x)).val = (flow B a t (reindex (mirror 0 0) σ) x).val
  rw [flow_apply, flow_apply, h]
  rfl

theorem dependsOn_move {U : Set Site} {F : SpinConfiguration N → ℝ} (hF : DependsOn F U) (t : ℝ) :
    DependsOn (fun σ => F ((rotation B a).move t σ)) U := fun σ τ h => hF fun x hx => Subtype.ext (by
  change (flow B a t σ x).val = (flow B a t τ x).val
  rw [flow_apply, flow_apply, h x hx])

/-- The change of the energy of a set of bonds with weights. It only sees the
bonds which meet the support of the angles. -/
theorem sum_change_eq {I J : Finset LatticeBond} {w : LatticeBond → ℝ}
    (hI : ∀ e ∈ I, e ∉ J → w e = 0 ∨ a e.1 = 0 ∧ a (target e) = 0)
    (hJ : ∀ e ∈ J, e ∉ I → w e = 0 ∨ a e.1 = 0 ∧ a (target e) = 0) (t : ℝ)
    (σ : SpinConfiguration N) :
    ∑ e ∈ I, w e * (bondRead B 0 e ((rotation B a).move t σ) - bondRead B 0 e σ) =
      ∑ e ∈ J, w e * (bondRead B 0 e ((rotation B a).move t σ) - bondRead B 0 e σ) := by
  classical
  have hz {e : LatticeBond} (h : w e = 0 ∨ a e.1 = 0 ∧ a (target e) = 0) :
      w e * (bondRead B 0 e ((rotation B a).move t σ) - bondRead B 0 e σ) = 0 := by
    rcases h with h | ⟨h, h'⟩
    · rw [h, zero_mul]
    · change w e * (bondRead B 0 e (flow B a t σ) - _) = 0
      rw [bondRead_zero_move e h h', sub_self, mul_zero]
  rw [← Finset.sum_inter_add_sum_sdiff I J, ← Finset.sum_inter_add_sum_sdiff J I, Finset.inter_comm J I]
  congr 1
  rw [Finset.sum_eq_zero fun e he => hz (hI e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2),
    Finset.sum_eq_zero fun e he => hz (hJ e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2)]

theorem halfEnergy_change (β : ℝ) (I : Finset LatticeBond) (σ τ : SpinConfiguration N) :
    halfEnergy β I τ - halfEnergy β I σ =
      ∑ e ∈ I, β * share e * (bondRead B 0 e τ - bondRead B 0 e σ) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
