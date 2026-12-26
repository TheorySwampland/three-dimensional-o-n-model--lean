module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Result

/-! An independent record as a one-round scan with unconditional acceptance.
The proof of the information bound required no restriction on decision thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b : Fin N}
  (hab : a ≠ b) {H : Config T N → ℝ} (p : ℝ)

def single (T : Type) [Fintype T] (p : ℝ) : Plan T 1 where
  order := (Fintype.equivFin T).symm
  p _ := p
  lower _ := -2
  byTwo _ := false

theorem enter_single (H : Config T N → ℝ) (ω : Tape T 1) (σ : Config T N) (i : Slot T 1) :
    enter hab H (single T p) ω σ i := by
  intro j hj he _
  have h : j = i := by
    rw [← (single T p).atSite_site j, he, Subsingleton.elim (stage j) (stage i),
      (single T p).atSite_site]
  exact hj.ne h

theorem accept_single (hH : Continuous H) (ω : Tape T 1) (σ : Config T N) (i : Slot T 1) :
    accept hab H (single T p) ω σ i := by
  rw [accept_iff]
  refine ⟨enter_single hab p H ω σ i, ?_⟩
  have he : statistic (single T p) a b i =
      coordinate (Sum.inr ((single T p).site i) : Vertex T) a := by
    funext τ
    rfl
  rw [he]
  have hh := Record.abs_look_le hab hH
    (Variance.continuous_coordinate (Sum.inr ((single T p).site i) : Vertex T) a)
    (Variance.abs_coordinate_le _ _) (S := read hab H (single T p) ω σ i) σ
  exact le_trans (by change (-2 : ℝ) ≤ -1; norm_num) (abs_le.mp hh).1

theorem finish_single (hH : Continuous H) (ω : Tape T 1) (σ : Config T N) :
    finish hab H (single T p) ω 0 σ = chosen (ω 0) := by
  ext v
  rw [finish, mem_collected]
  constructor
  · rintro ⟨i,_,rfl,_,hb⟩
    rw [Plan.bit, Subsingleton.elim (stage i) 0] at hb
    exact Record.inr_mem_chosen.mpr hb
  · rcases v with x | x
    · exact fun h => False.elim (Record.inl_notMem_chosen h)
    · intro hx
      refine ⟨(single T p).atSite 0 x,by simp,?_,accept_single hab p hH ω σ _,?_⟩
      · rw [Plan.site_atSite]
      · rw [Plan.bit, stage_atSite, Plan.site_atSite]
        exact Record.inr_mem_chosen.mp hx

theorem intensity_single [Nonempty T] (hH : Continuous H) :
    intensity hab H (single T p) 0 = p := by
  have he : entrance hab H (single T p) 0 = fun _ _ _ => 1 := by
    funext x ω σ
    exact ite_eq_left (enter_single hab p H ω σ _)
  have hi : Finset.Iic (0 : Fin 1) = {0} := by ext i; simp
  rw [intensity, hi, Finset.sum_singleton, he, Sweep.avg_const _ hH, Real.sqrt_one, mul_one]
  rfl

omit [DecidableEq T] in
theorem path_single (ω : Tape T 1) : pathMass (single T p).p ω = coin p (ω 0) := by
  rw [pathMass, Fintype.prod_unique]
  rfl

theorem info_single {κ : Type} [Fintype κ] (hH : Continuous H)
    (D : Channel (T → Spin N) κ) :
    info hab hH (single T p) 0 D = (Fintype.card T : ℝ)⁻¹ *
      ∑ ω, coin p ω * mean H (fun σ => D.entropy (record hab hH (chosen ω) σ)) := by
  unfold info scaled
  congr 1
  let e : Tape T 1 ≃ (T → Bool) :=
    { toFun := fun ω => ω 0
      invFun := fun ω _ => ω
      left_inv := fun ω => funext fun i => congrArg ω (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun ω => ?_
  simp only [path_single, terminal, posterior, finish_single hab p hH]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
