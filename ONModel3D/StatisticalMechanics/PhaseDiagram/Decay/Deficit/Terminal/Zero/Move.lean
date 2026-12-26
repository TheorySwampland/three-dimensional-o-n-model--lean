module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Low
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Average

/-! The common shift records an old level in the marked band. This gives the full
quarter power of the width for the two low zero-field cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R g : ℕ} {s₀ w u C : ℝ} {t : ℤ} {J : Type} [Fintype J] [DecidableEq J]
  {D U : Finset Site} {S : J → Finset Site}

theorem slide_mem {x : Site} {d : ℤ} (hw : w ≤ 1)
    (hx : |x 1| ≤ R ∧ |x 2| ≤ R) (ha : 0 < x 0 + d) (hb : (x 0:ℝ) + d ≤ w*R) :
    slide d x ∈ slab 1 w R := by
  have hc : x 0 + d ≤ R := by
    have h' := hb.trans (mul_le_of_le_one_left (Nat.cast_nonneg R) hw)
    exact_mod_cast h'
  refine mem_slab.mpr ⟨?_,ha,?_,?_,?_⟩
  · intro k
    fin_cases k
    · change -(R:ℤ) ≤ x 0 + d ∧ x 0 + d ≤ R
      omega
    · exact abs_le.mp hx.1
    · exact abs_le.mp hx.2
  · change ((x 0+d:ℤ):ℝ) ≤ _
    rwa [Int.cast_add]
  · rw [one_mul]
    change |(x 1:ℝ)| ≤ _
    exact_mod_cast hx.1
  · rw [one_mul]
    change |(x 2:ℝ)| ≤ _
    exact_mod_cast hx.2

theorem shift_full (hw : w ≤ 1/8) (d : Fin (R/2)) (x : ↥(slab s₀ w R)) :
    slide d.val x.val ∈ slab 1 1 R := by
  obtain ⟨hx,ha,hb,-⟩ := mem_slab.mp x.property
  refine slide_mem le_rfl ⟨abs_le.mpr (hx 1),abs_le.mpr (hx 2)⟩ (by omega) ?_
  have hd : 2*d.val ≤ R := by omega
  have hd' : 2*(d.val:ℝ) ≤ R := by exact_mod_cast hd
  push_cast
  linarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) R),
    Nat.cast_nonneg (α := ℝ) R]

theorem shift_cross (hν : IsReflectionPositiveState ν.toMeasure)
    (h : ∀ d : Fin g, ∀ x : ↥D, slide d.val x.val ∈ U)
    (s : J → Prop) [DecidablePred s] (a : J) {I : Finset ℤ}
    (hi : ∀ x ∈ S a, x 0 ∈ I) [DecidableEq ({j // ¬s j} → ↥D)]
    [DecidableEq ({j // ¬s j} → ↥U)] :
    (g:ℝ)*Schatten.norm 4 (Matrix.of (bend s (clip D S (baseJet i j ν R))))^4 ≤
      #I*Schatten.norm 4 (Matrix.of (bend s (fun x : J → ↥U =>
        |baseJet i j ν R fun a => (x a).val|)))^4 := by
  let f (d : Fin g) (x : ↥D) : ↥U := ⟨slide d.val x.val,h d x⟩
  have hf (d : Fin g) : Function.Injective (f d) := fun _ _ h =>
    Subtype.ext (slide_inj _ (congrArg Subtype.val h))
  let pick₀ (D : Finset Site) (x : {j // s j} → ↥D) (y : {j // ¬s j} → ↥D) :=
    ((if h : s a then x ⟨a,h⟩ else y ⟨a,h⟩).val 0)
  refine fourth_average (fun d x => f d ∘ x) (fun d => Function.Injective.comp_left (hf d))
    (fun d y => f d ∘ y) (fun d => Function.Injective.comp_left (hf d))
    (pick₀ D) (pick₀ U) ?_ (fun _ _ => abs_nonneg _) ?_ ?_
  · intro d x y
    unfold pick₀
    split_ifs <;> rfl
  · intro x y hx
    rw [bend,clip] at hx
    split_ifs at hx with ha
    · exact hi _ (ha a)
    · exact absurd rfl hx
  · intro d x y
    let z : J → ↥D := fun i => if k : s i then x ⟨i,k⟩ else y ⟨i,k⟩
    have he : (fun i => if k : s i then (f d ∘ x) ⟨i,k⟩ else (f d ∘ y) ⟨i,k⟩) =
        fun i => f d (z i) := by funext i; unfold z; split_ifs <;> rfl
    rw [bend,bend,he,clip]
    split_ifs
    · exact le_of_eq (congrArg abs (joint_shift hν d.val (fun a => (z a).val) _).symm)
    · rw [abs_zero]; exact abs_nonneg _


theorem quarter_of_pow {x y : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hR : 2 ≤ R) {I : Finset ℤ} (hI : (#I:ℝ) ≤ u*R)
    (h : (((R/2:ℕ):ℝ))*x^4 ≤ #I*y^4) :
    x ≤ 2*y*u^(1/4:ℝ) := by
  have h₂ : (0:ℝ) < (R/2:ℕ) := by exact_mod_cast (by omega : 0 < R/2)
  have h₃ : (R:ℝ) ≤ 4*((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : R ≤ 4*(R/2))
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow,← Real.rpow_natCast (u^(1/4:ℝ)),← Real.rpow_mul hu,
    show (1/4:ℝ)*(↑(4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  refine le_of_mul_le_mul_left (h.trans ?_) h₂
  have h₄ : (#I:ℝ) ≤ u*(16*((R/2:ℕ):ℝ)) :=
    hI.trans (mul_le_mul_of_nonneg_left (by linarith) hu)
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ y^4)).trans_eq ?_
  ring

theorem Signed.marked (h : Signed i j ν R C) (hν : IsReflectionPositiveState ν.toMeasure)
    (hR : 2 ≤ R) (hw : w ≤ 1/8) (hu : 0 ≤ u) (h₂ : 2 ≤ Fintype.card J)
    (h₃ : Fintype.card J ≤ 3) (s : J → Prop) [DecidablePred s] (hs : ∃ a, s a)
    (hs' : ∃ a, ¬s a) (a : J) (hi : ∀ x ∈ S a, x 0 ∈ levels t u R) :
    Cross 4 (bend s (clip (slab s₀ w R) S (baseJet i j ν R))) (2*C*u^(1/4:ℝ)) := by
  intro _
  have hR₁ : 1/(R:ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ R)
  have h₁ := h.low hR₁ le_rfl h₂ h₃ s hs hs' abs (fun x => (abs_abs x).le)
  rw [Real.one_rpow,mul_one] at h₁
  have h₄ := (norm_down (by norm_num : (0:ℝ) < 13/4)
    (by norm_num : (13:ℝ)/4 ≤ 4) _).trans h₁
  have e := shift_cross (i := i) (j := j) (R := R) hν (shift_full (R := R) (s₀ := s₀) hw) s a hi
  refine (quarter_of_pow (Schatten.norm_nonneg _ _) hu hR (card_levels hu) e).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by positivity)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
