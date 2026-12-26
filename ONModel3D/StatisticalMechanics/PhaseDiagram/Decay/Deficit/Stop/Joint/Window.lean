module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Mark

/-! A short interval meets at most two cells at a comparable scale. This permits the
low order tests for every short interval to be checked on the dyadic marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Finset Schatten Ladder
open scoped Classical

variable {R : ℕ} {s w : ℝ} {u : ℝ}

theorem level_size (hR : 0 < R) (hu : 1/(R:ℝ) ≤ u) (hu' : u ≤ 1) :
    ∃ (k : Fin (Nat.log 2 (R+1) + 1)), u * R * (2:ℝ)^k.val ≤ R+1 ∧
      ((1:ℝ)/2)^k.val ≤ 4 * u := by
  let z := ⌈u*R⌉₊
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h₁ : 1 ≤ u * R := (div_le_iff₀ hR').mp hu
  have hz : 0 < z := Nat.ceil_pos.mpr (by linarith)
  have hzR : z ≤ R := Nat.ceil_le.mpr (mul_le_of_le_one_left hR'.le hu')
  have hz' : (z:ℝ) ≤ 2 * (u*R) := by
    have h₂ : (z:ℝ) < u*R + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let k := Insert.level R z
  have hk : k ≤ Nat.log 2 (R+1) := Nat.log_mono_right (Nat.div_le_self _ _)
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (Nat.le_ceil (u*R)) (by positivity :
        (0:ℝ) ≤ 2^k)).trans ?_
    exact_mod_cast Insert.level_le (hzR.trans (Nat.le_succ _)) hz
  · have h₂ : (R:ℝ)+1 < (z:ℝ)*(2*2^k) := by exact_mod_cast Insert.lt_level (T := R) hz
    have h₃ := h₂.trans_le (mul_le_mul_of_nonneg_right hz' (by positivity))
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hR'
    change _ ≤ 4 * u * 2^k * R
    linarith

namespace Tag

theorem at_level (s w : ℝ) (k : Fin (Nat.log 2 (R+1) + 1)) (a : ℕ) :
    ∃ I : Tag R, I.width = ((1:ℝ)/2)^k.val ∧ ∀ x : ↥(slab s w R),
      Insert.dyadic R k.val (x.val 0).toNat = a → x ∈ I.region s w := by
  by_cases h : a < 2^k.val
  · exact ⟨⟨k,⟨a,h⟩⟩,rfl,fun x hx => Fin.ext hx⟩
  · refine ⟨⟨k,⟨0,by positivity⟩⟩,rfl,fun x hx => False.elim (h ?_)⟩
    rw [← hx]
    exact Insert.dyadic_lt (Nat.le_of_lt_succ (Cut.slabHeight x).isLt)

/-- Two marks suffice for a restriction to a band, including bands meeting a boundary. -/
theorem cover (hR : 0 < R) (s w : ℝ) (t : ℤ) (hu : 1/(R:ℝ) ≤ u) (hu' : u ≤ 1) :
    ∃ I J : Tag R, I.width ≤ 4 * u ∧ J.width ≤ 4 * u ∧
      band (slab s w R) t u R ⊆ I.region s w ∪ J.region s w := by
  obtain ⟨k,hk,hk'⟩ := level_size hR hu hu'
  let a := Insert.dyadic R k.val t.toNat
  obtain ⟨I,hI,h₁⟩ := at_level s w k a
  obtain ⟨J,hJ,h₂⟩ := at_level s w k (a+1)
  refine ⟨I,J,hI.trans_le hk',hJ.trans_le hk',fun x hx => ?_⟩
  have hx₀ := (mem_slab.mp x.property).2.1
  have htx : t.toNat ≤ (x.val 0).toNat := Int.toNat_le_toNat hx.1.le
  have h₃ : (x.val 0).toNat * 2^k.val ≤ t.toNat * 2^k.val + (R+1) := by
    have hx₁ : ((x.val 0).toNat : ℝ) ≤ t.toNat + u * R := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hx₀.le]
      exact hx.2.trans (add_le_add (by exact_mod_cast Int.self_le_toNat t) le_rfl)
    have h₄ := mul_le_mul_of_nonneg_right hx₁ (by positivity : (0:ℝ) ≤ 2^k.val)
    rw [add_mul] at h₄
    exact_mod_cast h₄.trans (add_le_add le_rfl hk)
  have h₄ : a ≤ Insert.dyadic R k.val (x.val 0).toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ htx)
  have h₅ : Insert.dyadic R k.val (x.val 0).toNat ≤ a+1 := by
    unfold a Insert.dyadic
    rw [← Nat.add_div_right _ (Nat.succ_pos R)]
    exact Nat.div_le_div_right h₃
  rcases h₄.eq_or_lt with h | h
  · exact .inl (h₁ x h.symm)
  · exact .inr (h₂ x (le_antisymm h₅ h))

end Tag

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
