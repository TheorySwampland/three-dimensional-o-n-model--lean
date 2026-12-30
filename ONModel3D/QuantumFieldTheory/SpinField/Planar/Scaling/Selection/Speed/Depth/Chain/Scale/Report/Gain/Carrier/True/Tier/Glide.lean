module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Slim
public import ONModel3D.StatisticalMechanics.ExternalField.Model
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Atom
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shifts of slim vectors are slim. A sum of long shifts of small slim
vectors differs from the sum of the vectors by three unit shift
differences of slim vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Real (exp)
open Recovery.Letter (Word)
open StatisticalMechanics.ExternalField (length)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {d D : ℝ} {V : Hilbert p}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem translate_lp (hh : Homogeneous p) {a : ℝ} (hV : MemLp V k p.toMeasure ∧ lpNorm V k p.toMeasure ≤ a)
    (w : Site) : MemLp (translate hh w V) k p.toMeasure ∧ lpNorm (translate hh w V) k p.toMeasure ≤ a :=
  ⟨(hV.1.comp_measurePreserving (Layer.shift_preserves hh w)).ae_eq (Layer.translate_ae hh w V).symm,
    (Layer.translate_norm hh w V k).trans_le hV.2⟩

/-- A shifted function of a box is a function of a larger box. -/
theorem expand_translate (hh : Homogeneous p) {w : Site} {s m r : ℕ} (hw : w ∈ box s) (hr : m+s ≤ r)
    (f : Word A m → ℝ) : ∃ g : Word A r → ℝ,
      translate hh w ((Hilbert.tests p).expand (box m) f) = (Hilbert.tests p).expand (box r) g := by
  have hm (i : Site) (hi : i ∈ box m) : w+i ∈ box r := by
    refine Critical.Cut.box_subset hr ?_
    rw [Critical.mem_box_norm,Nat.cast_add,add_comm (m:ℝ)]
    exact (norm_add_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hw) (Critical.mem_box_norm.mp hi))
  let F (n : ℕ) : Word A n → ℝ := if h : n = m then h ▸ f else 0
  have hF : F m = f := by simp [F]
  let g : Word A r → ℝ := fun y => f fun i => y ⟨w+i.val,hm i.val i.property⟩
  refine ⟨g,Lp.ext ?_⟩
  have h₁ := atom_ae hh F m w
  rw [atom,hF] at h₁
  exact h₁.trans (Meet.Terminal.evaluate_word p (box r) g).symm

theorem lo_translate (hh : Homogeneous p) {w : Site} {s m r : ℕ} (hw : w ∈ box s) (hr : m+s ≤ r) (V : Hilbert p) :
    lo hp r (translate hh w (lo hp m V)) = translate hh w (lo hp m V) := by
  have hf : lo hp m V = (Hilbert.tests p).expand (box m) fun y => (Hilbert.sample p hp).average (box m) y V :=
    (Hilbert.sample p hp).localize_apply (box m) V
  obtain ⟨g,hg⟩ := expand_translate hh hw hr fun y => (Hilbert.sample p hp).average (box m) y V
  rw [hf,hg]
  exact (Hilbert.sample p hp).localize_expand subset_rfl g

theorem Slim.translate (hh : Homogeneous p) (hk : 2 ≤ k) (hd : 0 < d) (h : Slim hp k d D V) {w : Site} {s : ℕ}
    (hw : w ∈ box s) : Slim hp k d (2*(1-exp (-d))⁻¹*exp (d*s)*D) (Layer.translate hh w V) := by
  have hk' : 1 ≤ k := by omega
  have hq : exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  have hq' : 1 ≤ (1-exp (-d))⁻¹ := (one_le_inv₀ (sub_pos.mpr hq)).mpr (by linarith only [Real.exp_pos (-d)])
  have hD := h.nonneg
  have hs : 1 ≤ exp (d*s) := Real.one_le_exp (by positivity)
  have hw' := translate_lp hh h.whole w
  refine ⟨⟨hw'.1,hw'.2.trans ?_⟩,fun r => ?_⟩
  · have h₁ : 1 ≤ 2*(1-exp (-d))⁻¹*exp (d*s) := by nlinarith only [hq',hs]
    exact le_mul_of_one_le_left hD h₁
  have he : exp (d*s)*exp (-(d*r)) = exp (d*((s:ℝ)-r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hr : s ≤ r
  · have h₁ := translate_lp hh (h.tail hk hd (r-s)) w
    rw [map_sub] at h₁
    have h₂ := lp_step hp hk' (S := box (r+1)) (U := box r) h₁
      (translate_lp hh (lp_localize hp hk' (box (r-s)) h.whole) w).1 (b := 0) (by
        have e₁ := lo_translate (hp := hp) hh hw (show r-s+s ≤ r+1 by omega) V
        have e₂ := lo_translate (hp := hp) hh hw (show r-s+s ≤ r by omega) V
        rw [e₁,e₂,sub_self]
        exact (Slim.zero (hp := hp) (d := d)).whole.2)
    refine h₂.trans_eq ?_
    rw [show 2*(1-exp (-d))⁻¹*exp (d*s)*D*exp (-(d*r)) = 2*(1-exp (-d))⁻¹*D*(exp (d*s)*exp (-(d*r))) by ring,he,
      show -(d*((r-s : ℕ):ℝ)) = d*((s:ℝ)-r) by rw [Nat.cast_sub hr]; ring]
    ring
  · refine (step_lp hk' hw' r (r+1)).2.trans ?_
    have h₃ : 1 ≤ exp (d*s)*exp (-(d*r)) := by
      rw [he]
      have : (r:ℝ) ≤ s := by exact_mod_cast (not_le.mp hr).le
      exact Real.one_le_exp (mul_nonneg hd.le (by linarith only [this]))
    have h₄ : 1 ≤ (1-exp (-d))⁻¹*(exp (d*s)*exp (-(d*r))) := one_le_mul_of_one_le_of_one_le hq' h₃
    have h₅ := mul_le_mul_of_nonneg_left h₄ hD
    linarith only [h₅]

/-- The part of a path in the direction j. -/
def turnAt (v : Site) (j : Fin 3) : Site := fun i => if i < j then v i else 0

/-- The shifts along the part of the path in the direction j. -/
def along (hh : Homogeneous p) (X : Site → Hilbert p) (j : Fin 3) (v : Site) : Hilbert p :=
  ∑ i ∈ range (v j).toNat, translate hh (turnAt v j + Pi.single j (i:ℤ)) (X v)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem along_step (hh : Homogeneous p) (X : Site → Hilbert p) (j : Fin 3) {v : Site} (hv : 0 ≤ v j) :
    translate hh (Pi.single j 1) (along hh X j v) - along hh X j v =
      translate hh (turnAt v j + Pi.single j (v j)) (X v) - translate hh (turnAt v j) (X v) := by
  have h (i : ℕ) : translate hh (Pi.single j 1) (translate hh (turnAt v j + Pi.single j (i:ℤ)) (X v)) =
      translate hh (turnAt v j + Pi.single j ((i+1 : ℕ):ℤ)) (X v) := by
    rw [← ContinuousLinearMap.comp_apply,← Layer.translate_add]
    congr 2
    rw [add_left_comm,← Pi.single_add,add_comm (1:ℤ)]
    push_cast
    rfl
  have hs := sum_range_sub (fun i : ℕ => translate hh (turnAt v j + Pi.single j (i:ℤ)) (X v)) (v j).toNat
  rw [along,map_sum,← sum_sub_distrib]
  refine (sum_congr rfl fun i _ => by rw [h i]).trans (hs.trans ?_)
  rw [Int.toNat_of_nonneg hv]
  simp

omit [Fintype A] [MeasurableSingletonClass A] in
theorem along_sum (hh : Homogeneous p) {X : Site → Hilbert p} {v : Site} (h : (∃ j, v j < 0) → X v = 0) :
    ∑ j, (translate hh (Pi.single j 1) (along hh X j v) - along hh X j v) = translate hh v (X v) - X v := by
  by_cases hv : ∃ j, v j < 0
  · simp [along,h hv]
  · push Not at hv
    simp only [along_step hh X _ (hv _)]
    have e₀ : turnAt v 0 = 0 := by funext i; simp [turnAt]
    have e₁ : turnAt v 0 + Pi.single 0 (v 0) = turnAt v 1 := by
      funext i; fin_cases i <;> simp [turnAt]
    have e₂ : turnAt v 1 + Pi.single 1 (v 1) = turnAt v 2 := by
      funext i; fin_cases i <;> simp [turnAt]
    have e₃ : turnAt v 2 + Pi.single 2 (v 2) = v := by
      funext i; fin_cases i <;> simp [turnAt]
    rw [Fin.sum_univ_three,e₁,e₂,e₃,e₀,Layer.translate_zero,ContinuousLinearMap.id_apply]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
