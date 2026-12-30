module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vectors attached to finite sets which depend on the set only near
the origin. Their corner combinations are exponentially small in the
distance of the corner from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter Function MeasureTheory Reference
open Meet.Reading (Hilbert)
open Real (exp)
open Recovery.Layer.Band (domain)
open StatisticalMechanics.ExternalField (length)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical Topology

/-- The other corner in one direction. -/
def flip (j : Fin 3) (h : Fin 3 → Bool) : Fin 3 → Bool := update h j (!h j)

theorem flip_flip (j : Fin 3) (h : Fin 3 → Bool) : flip j (flip j h) = h := by
  simp [flip]

theorem sign_flip (j : Fin 3) (h : Fin 3 → Bool) : sign (flip j h) = -sign h := by
  rw [sign,sign,Fin.prod_univ_three,Fin.prod_univ_three]
  cases h₀ : h 0 <;> cases h₁ : h 1 <;> cases h₂ : h 2 <;> fin_cases j <;> simp [flip,update,h₀,h₁,h₂]

theorem pair_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (j : Fin 3) (X : (Fin 3 → Bool) → E) :
    ∑ h, sign h • X h = (1/2:ℝ) • ∑ h, sign h • (X h - X (flip j h)) := by
  have h₁ : ∑ h, sign h • X (flip j h) = -∑ h, sign h • X h := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_bijective (flip j) (Involutive.bijective (flip_flip j)) _ _ fun h => ?_
    rw [sign_flip,neg_smul,neg_neg]
  simp only [smul_sub,sum_sub_distrib]
  rw [h₁,smul_neg,sub_neg_eq_add,← add_smul]
  norm_num

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {c C d D : ℝ} {X : Finset Site → Hilbert p}

/-- Slim vectors of finite sets which feel only the part near the origin. -/
structure Stable (hp : ∀ S x, 0 < entries p S x) (k : ℕ) (c C d D : ℝ) (X : Finset Site → Hilbert p) : Prop where
  slim : ∀ U, Slim hp k d D (X U)
  close : ∀ (U U' : Finset Site) (n : ℕ), domain n ∩ U = domain n ∩ U' → ((0:Site) ∈ U ↔ (0:Site) ∈ U') →
    lpNorm (X U - X U' : Hilbert p) k p.toMeasure ≤ C*exp (-(c*n))
  off : ∀ U, (0:Site) ∉ U → X U = 0

/-- The corner combination seen from the cell v. -/
def crest (X : Finset Site → Hilbert p) (R : ℕ) (v : Site) : Hilbert p :=
  ∑ h : Fin 3 → Bool, sign h • X (seen R v h)

theorem Stable.pair (h : Stable hp k c C d D X) (hk : 1 ≤ k) (U U' : Finset Site) :
    MemLp (X U - X U' : Hilbert p) k p.toMeasure :=
  (((h.slim U).add hk ((h.slim U').neg hk)).whole.1).ae_eq (by rw [sub_eq_add_neg])

private theorem length_max {v : Site} (hv : 0 ≤ v) : ∃ j, length v ≤ 3*(v j:ℝ) := by
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 3)) v univ_nonempty
  refine ⟨j,?_⟩
  have h (i : Fin 3) : |(v i:ℝ)| ≤ v j := by
    rw [abs_of_nonneg (by exact_mod_cast hv i)]
    exact_mod_cast hj i (mem_univ i)
  rw [length,Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

/-- Far corners are small. -/
theorem crest_small (h : Stable hp k c C d D X) (hk : 1 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) {R : ℕ} {v : Site}
    (hv : 0 ≤ v) : Slim hp k d (4*C+8*D) (crest X R v) ∧
      lpNorm (crest X R v) k p.toMeasure ≤ (4*C+8*D)*exp (-(c/3*length v)) := by
  have hD := (h.slim ∅).nonneg
  have h₁ : Slim hp k d (8*D) (crest X R v) := by
    refine (Slim.sum hk univ fun g _ => (h.slim (seen R v g)).smul hk (sign g)).mono le_rfl (le_of_eq ?_)
    simp [abs_sign]
  refine ⟨h₁.mono le_rfl (by linarith only [hC]),?_⟩
  obtain ⟨j,hj⟩ := length_max hv
  have hvj : 0 ≤ v j := hv j
  by_cases hz : v j = 0
  · have h₂ : exp (-(c/3*length v)) ≥ 1 := by
      refine Real.one_le_exp ?_
      rw [hz,Int.cast_zero,mul_zero] at hj
      have := mul_nonneg (by positivity : (0:ℝ) ≤ c/3) (sub_nonneg.mpr hj)
      linarith only [this]
    have h₃ := h₁.whole.2
    nlinarith only [h₂,h₃,hC,hD]
  · obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hvj
    have hm₁ : 1 ≤ m := by omega
    have hg (g : Fin 3 → Bool) : lpNorm (X (seen R v g) - X (seen R v (flip j g)) : Hilbert p) k p.toMeasure ≤
        C*exp (-(c/3*length v)) := by
      have hmem {n : ℕ} (hn : n ≤ m-1) (u : Site) (hu : u ∈ box n) :
          u ∈ seen R v g ↔ u ∈ seen R v (flip j g) := by
        have hb := (box_mem_iff _ _).mp hu
        simp only [seen,mem_cells,Pi.sub_apply]
        refine forall_congr' fun i => and_congr_left fun _ => ?_
        by_cases hi : i = j
        · subst hi
          have e₁ := hb i
          have e₂ (g : Fin 3 → Bool) : step g i ≤ 1 := by unfold step; split_ifs <;> norm_num
          have e₃ := e₂ g
          have e₄ := e₂ (flip i g)
          have e₅ : ((n:ℕ):ℤ) ≤ m-1 := by omega
          constructor <;> intro _ <;> omega
        · rw [step,step,flip,update_of_ne hi]
      refine (h.close _ _ (m+3) ?_ ?_).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
      · ext u
        rw [mem_inter,mem_inter]
        exact and_congr_right fun hu => hmem (show m+3-4 ≤ m-1 by omega) u hu
      · exact hmem (Nat.zero_le _) 0 (Critical.mem_box_norm.mpr (by simp))
      · rw [hm] at hj
        push_cast at hj ⊢
        have := mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ) ≤ c/3)
        linarith only [this,hc]
    have h₃ (s : Finset (Fin 3 → Bool)) : MemLp (∑ g ∈ s, sign g • (X (seen R v g) - X (seen R v (flip j g))) :
        Hilbert p) k p.toMeasure ∧ lpNorm (∑ g ∈ s, sign g • (X (seen R v g) - X (seen R v (flip j g))) :
          Hilbert p) k p.toMeasure ≤ s.card*(C*exp (-(c/3*length v))) := by
      induction s using Finset.cons_induction with
      | empty => simpa using (Slim.zero (hp := hp) (k := k) (d := d)).whole
      | cons g s hs ih =>
        rw [sum_cons,card_cons]
        have e := lp_smul ⟨h.pair hk (seen R v g) (seen R v (flip j g)),hg g⟩ (sign g)
        rw [abs_sign,one_mul] at e
        have e' := lp_add hk e ih
        exact ⟨e'.1,e'.2.trans_eq (by push_cast; ring)⟩
    have h₄ := (lp_smul (h₃ univ) (1/2)).2
    rw [crest,pair_sum j]
    refine h₄.trans ?_
    have h₅ : ((univ : Finset (Fin 3 → Bool)).card:ℝ) = 8 := by simp
    rw [h₅,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h₆ : 0 ≤ D*exp (-(c/3*length v)) := by positivity
    linarith only [h₆]

/-- Corner combinations are slim with an exponentially small size. -/
theorem crest_slim (h : Stable hp k c C d D X) (hk : 1 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) {R : ℕ} {v : Site}
    (hv : 0 ≤ v) : Slim hp k (d/2) (2*(4*C+8*D)*exp (-(c/6*length v))) (crest X R v) := by
  have hD := (h.slim ∅).nonneg
  obtain ⟨h₁,h₂⟩ := crest_small h hk hc hC (R := R) hv
  have hl : 0 ≤ length v := sum_nonneg fun _ _ => abs_nonneg _
  have h₃ := h₁.shrink hk h₂ (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    have : 0 ≤ c/3*length v := by positivity
    linarith only [this])))
  refine h₃.mono le_rfl (le_of_eq ?_)
  have he : (4*C+8*D)*exp (-(c/3*length v))*(4*C+8*D) = ((4*C+8*D)*exp (-(c/6*length v)))^2 := by
    rw [mul_pow,← Real.exp_natCast_mul]
    push_cast
    rw [show (2:ℝ)*(-(c/6*length v)) = -(c/3*length v) by ring]
    ring
  rw [he,Real.sqrt_sq (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
