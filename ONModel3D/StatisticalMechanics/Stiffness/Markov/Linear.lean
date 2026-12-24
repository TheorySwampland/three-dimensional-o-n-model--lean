module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Aperture
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection
import Mathlib.Tactic

/-! The replacement of a plane by a finite square for weighted sums of currents and
of single spins, on either side of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory CenterPlane
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Readings of the other side at distance at least one from the plane. -/
def OffSide (i : Fin 3) (o : Site) (r : ℕ) (A : Finset Site) : Prop :=
  ∀ x ∈ A, x - o ∈ box r ∧ o i + 1 ≤ x i

theorem image_sum (i : Fin 3) (c : ℤ) {ι : Type} [Fintype ι] (b : ι → ℝ)
    (F : ι → C(SpinConfiguration N,ℝ)) :
    image i c (∑ a, b a • F a) = ∑ a, b a • image i c (F a) := by
  ext σ
  simp [image,ContinuousMap.coe_sum]

private theorem mirror_box {i : Fin 3} {o x : Site} {r : ℕ} (hx : x - o ∈ box r) :
    mirror i (o i) x - o ∈ box r := by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hx ⊢
  intro j
  have h₁ := hx j
  rw [Pi.sub_apply] at h₁ ⊢
  by_cases hj : j = i
  · subst hj
    rw [mirror_apply]
    omega
  · have h₂ : mirror i (o i) x j = x j := Function.update_of_ne hj _ _
    rwa [h₂]

/-- The estimate for readings which all lie on one side, whichever it is. -/
theorem aperture_side (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (o : Site) (D : ℕ) {ι : Type} [Fintype ι] (b : ι → ℝ)
      (F : ι → C(SpinConfiguration N,ℝ)) (A : ι → Finset Site), (∀ a, ‖F a‖ ≤ 1) →
      (∀ a, (A a).card ≤ 2) → (∀ a, DependsOn (⇑(F a)) (A a : Set Site)) →
      ((∀ a, OnSide i o (D/3) (A a)) ∨ ∀ a, OffSide i o (D/3) (A a)) →
        (∫ σ, (given ν (level i (o i)) (⇑(∑ a, b a • F a)) σ -
          given ν (patch i o D : Set Site) (⇑(∑ a, b a • F a)) σ) ^ 2 ∂ν.toMeasure) ≤
            C / (1 + D) * (∑ a, |b a|) ^ 2 := by
  obtain ⟨C,hC,h⟩ := aperture hN hβ hν
  refine ⟨C,hC,fun i o D ι _ b F A hF hA hd ho => ?_⟩
  rcases ho with ho | ho
  · exact h i o D b F A hF hA hd ho
  have h₁ := h i o D b (fun a => image i (o i) (F a)) (fun a => (A a).image (mirror i (o i)))
    (fun a => (ContinuousMap.norm_le _ zero_le_one).mpr fun σ =>
      ((F a).norm_coe_le_norm _).trans (hF a))
    (fun a => Finset.card_image_le.trans (hA a))
    (fun a σ τ he => hd a fun x hx => he (mirror i (o i) x)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))) fun a x hx => by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hzb,hzi⟩ := ho a z hz
        exact ⟨mirror_box hzb,by rw [mirror_apply]; omega⟩
  rw [← image_sum] at h₁
  refine Eq.trans_le (integral_congr_ae ?_) h₁
  filter_upwards [given_image hβ hν (Set.Subset.refl (level i (o i))) (∑ a, b a • F a),
    given_image hβ hν (patch_subset i o D) (∑ a, b a • F a)] with σ h₂ h₃
  rw [h₂,h₃]

/-- The current of one bond as a continuous reading. -/
def flow (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (j : Fin 3) (x : Site) :
    C(SpinConfiguration N,ℝ) := ⟨current β T j x,Generator.continuous_current⟩

theorem norm_flow_le (hβ : 0 ≤ β) (T : SpinSpace N →L[ℝ] SpinSpace N) (j : Fin 3) (x : Site) :
    ‖flow β T j x‖ ≤ β * ‖T‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun σ => ?_
  change ‖β * ⟪T (σ x).val,(σ (x + Pi.single j 1)).val⟫_ℝ‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) hβ
  have h := T.le_opNorm (σ x).val
  rw [norm_eq_of_mem_sphere,mul_one] at h ⊢
  exact h

theorem norm_component_le (u : SpinSpace N) (x : Site) : ‖component u x‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun σ => ?_
  change ‖⟪u,(σ x).val⟫_ℝ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere,mul_one]

/-- A weighted sum of currents and of spin components. -/
def reading (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : ι → ℝ) (j : ι → Fin 3) (x : ι → Site) (c : κ → ℝ) (w : κ → SpinSpace N) (y : κ → Site) :
    C(SpinConfiguration N,ℝ) :=
  ∑ a, b a • flow β T (j a) (x a) + ∑ k, c k • component (w k) (y k)

/-- The finite square predicts sums of currents and spins up to order `1/D`. -/
theorem aperture_reading (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (T : SpinSpace N →L[ℝ] SpinSpace N) : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (o : Site) (D : ℕ)
      {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → ℝ) (j : ι → Fin 3) (x : ι → Site)
      (c : κ → ℝ) (w : κ → SpinSpace N) (y : κ → Site), (∀ k, ‖w k‖ ≤ 1) →
      (((∀ a, OnSide i o (D/3) {x a,x a + Pi.single (j a) 1}) ∧ ∀ k, OnSide i o (D/3) {y k}) ∨
        (∀ a, OffSide i o (D/3) {x a,x a + Pi.single (j a) 1}) ∧ ∀ k, OffSide i o (D/3) {y k}) →
        (∫ σ, (given ν (level i (o i)) (⇑(reading β T b j x c w y)) σ -
          given ν (patch i o D : Set Site) (⇑(reading β T b j x c w y)) σ) ^ 2 ∂ν.toMeasure) ≤
            C / (1 + D) * (∑ a, |b a| + ∑ k, |c k|) ^ 2 := by
  obtain ⟨C,hC,h⟩ := aperture_side hN hβ hν
  let M := β * ‖T‖ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  refine ⟨C * M ^ 2,by positivity,fun i o D ι κ _ _ b j x c w y hw ho => ?_⟩
  let F : ι ⊕ κ → C(SpinConfiguration N,ℝ) :=
    Sum.elim (fun a => M⁻¹ • flow β T (j a) (x a)) fun k => component (w k) (y k)
  let e : ι ⊕ κ → ℝ := Sum.elim (fun a => M * b a) c
  let A : ι ⊕ κ → Finset Site :=
    Sum.elim (fun a => {x a,x a + Pi.single (j a) 1}) fun k => {y k}
  have he : reading β T b j x c w y = ∑ a, e a • F a := by
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) rfl
    change b a • _ = (M * b a) • (M⁻¹ • _)
    rw [smul_smul,mul_right_comm,mul_inv_cancel₀ hM0.ne',one_mul]
  have h₁ := h i o D e F A (fun a => by
    rcases a with a | k
    · change ‖M⁻¹ • flow β T (j a) (x a)‖ ≤ 1
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hM0.le,inv_mul_le_iff₀ hM0,mul_one]
      exact (norm_flow_le hβ.le T _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (norm_component_le _ _).trans (hw k)) (fun a => by
    rcases a with a | k
    · exact Finset.card_le_two
    · exact (Finset.card_singleton _).trans_le one_le_two) (fun a => by
    rcases a with a | k
    · intro σ τ hs
      change M⁻¹ * current β T (j a) (x a) σ = M⁻¹ * current β T (j a) (x a) τ
      rw [Isotropy.current_dependsOn (β := β) (T := T) (j a) (x a) hs]
    · intro σ τ hs
      exact component_dependsOn (w k) (y k) fun z hz => hs z (by simpa [A] using hz)) (by
    rcases ho with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl fun a => by rcases a with a | k; exacts [h₁ a,h₂ k]
    · exact .inr fun a => by rcases a with a | k; exacts [h₁ a,h₂ k])
  rw [← he] at h₁
  refine h₁.trans ?_
  have h₂ : ∑ a, |e a| ≤ M * (∑ a, |b a| + ∑ k, |c k|) := by
    rw [Fintype.sum_sum_type,mul_add,Finset.mul_sum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      (le_mul_of_one_le_left (Finset.sum_nonneg fun k _ => abs_nonneg _) hM)
    change |M * b a| = _
    rw [abs_mul,abs_of_pos hM0]
  have h₃ := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => abs_nonneg _) h₂ 2
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
