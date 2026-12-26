module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Tick

/-! A successful proposed reading is made only at an unread pendant. Replacing that
spin leaves the preceding history unchanged, so that the entrance weight is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram Function
open Moderate.Record (continuous_dyadicAction)
open Moderate.Variance (Tame)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
  {R : ℕ} {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  (P : Plan T R) (j : Fin R) (x : T) (ω : Tape T R)

include hH in
theorem entrance_weight : Weight hab H P j (entrance hab H P j) where
  measurable x ω := (Variance.tame_test (measurableSet_enter hab H P ω (P.atSite j x) hH)).1
  nonneg x ω σ := by unfold entrance; split <;> norm_num
  le_one x ω σ := by unfold entrance; split <;> norm_num
  known x ω σ τ he := by
    have hh := earlier hab H P ω σ ω τ (P.atSite j x) (fun _ _ => rfl) he
    simp only [entrance, hh.2.1]

theorem weight_bounded {w : Table T R N} (hw : Weight hab H P j w) : Tame (w x ω) :=
  ⟨hw.measurable _ _, 1, fun σ => (abs_of_nonneg (hw.nonneg _ _ σ)).trans_le (hw.le_one _ _ σ)⟩

theorem pre_unread (σ : Config T N) (he : enter hab H P ω σ (P.atSite j x)) :
    Sum.inr x ∉ pre hab H P ω (P.atSite j x) σ := by
  have hh := pending hab H P ω σ he
  rw [Plan.site_atSite] at hh
  exact hh

theorem pre_inl (σ : Config T N) (t : T) : Sum.inl t ∉ pre hab H P ω (P.atSite j x) σ :=
  fun hv => Record.inl_notMem_chosen (read_subset hab H P ω σ (P.atSite j x) hv)

theorem updated_past (σ : Config T N) (u : Spin N)
    (ha : accept hab H P ω (update σ (.inr x) u) (P.atSite j x)) :
    pre hab H P ω (P.atSite j x) (update σ (.inr x) u) = pre hab H P ω (P.atSite j x) σ ∧
    enter hab H P ω σ (P.atSite j x) ∧
    posterior hab hH (pre hab H P ω (P.atSite j x)) (update σ (.inr x) u) =
      posterior hab hH (pre hab H P ω (P.atSite j x)) σ := by
  let τ := update σ (.inr x) u
  let i := P.atSite j x
  have he := ((accept_iff hab H P ω τ i).mp ha).1
  have hx := pre_unread hab P j x ω τ he
  have hs (v) (hv : v ∈ pre hab H P ω i τ) :
      spinProj a b (τ v) = spinProj a b (σ v) := by
    have hn : v ≠ .inr x := by rintro rfl; exact hx hv
    rw [show τ v = σ v from update_of_ne hn _ _]
  obtain ⟨hr,he',_⟩ := earlier hab H P ω τ ω σ i (fun _ _ => rfl) hs
  have hq : pre hab H P ω i σ = pre hab H P ω i τ := hr
  refine ⟨hq.symm, he'.mpr he, ?_⟩
  change record hab hH (pre hab H P ω i τ) τ = record hab hH (pre hab H P ω i σ) σ
  rw [hq, record_known hab hH _ τ σ hs]

variable {β s h : ℝ} {k : ℕ} (D : Channel (DyadicTorus k → Spin N) κ)

theorem proposed_update_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (P : Plan (DyadicTorus k) R) (j : Fin R) (x : DyadicTorus k)
    (ω : Tape (DyadicTorus k) R) (σ : Config (DyadicTorus k) N) (u : Spin N) :
    let H := dyadicAction β a b k s h
    let hH := continuous_dyadicAction β a b k s h
    let E := posterior hab hH (pre hab H P ω (P.atSite j x)) σ
    let M := priorLaw β a b k s h
    let z := spinProj a b u
    let w := entrance hab H P j x ω σ
    proposed hab hH D P (P.atSite j x) ω (update σ (.inr x) u) ≤
      toll * (w * D.gain E (centered M (Information.signal (density hab z) x)) +
        (s + h) ^ 2 * w) := by
  intro H hH E M z w
  let τ := update σ (.inr x) u
  let i := P.atSite j x
  unfold proposed
  rw [Plan.site_atSite]
  split
  · rename_i ha
    have he := ((accept_iff hab H P ω τ i).mp ha).1
    have hx := pre_unread hab P j x ω τ he
    have hb := increment_insert (β := β) hab D hs hs1 hh hh1 (pre_inl hab P j x ω τ) hx τ
    obtain ⟨_,he',hp⟩ := updated_past hab hH P j x ω σ u ha
    have hw : w = 1 := ite_eq_left he'
    have hu : spinProj a b (τ (.inr x)) = z := by simp [τ, z]
    dsimp only [E,H]
    rw [hw, one_mul, mul_one, ← hp]
    dsimp only at hb
    rw [hu] at hb
    exact hb
  · have hw : 0 ≤ w := (entrance_weight hab hH P j).nonneg _ _ _
    exact mul_nonneg toll_pos.le (add_nonneg (mul_nonneg hw (D.gain_nonneg _ _))
      (mul_nonneg (sq_nonneg _) hw))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
