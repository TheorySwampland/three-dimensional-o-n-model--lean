module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Flow
public import UniqueCFT.Analysis.Rigidity.Approx.Derivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enlarge the observation labels by all convergent functions of
the input. Their lifts are ordinary compositions. Their directional
derivatives satisfy the same factorial estimate as the original labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing

open MvPowerSeries Selection.Terminal Selection.Projection Selection.Branch Selection.Rank
open Selection.Linear
open UniqueCFT.Rigidity.Approx (Conv Bound convergent)

variable {ι α : Type}

def partialAt (x : convergent ι) (i : ι) : convergent ι :=
  ⟨pderiv i x.val,Conv.pderiv x.property i⟩

theorem coordinate_growth (x : convergent ι) :
    ∃ B > (0:ℝ), ∀ w : List ι, ‖constantCoeff (w.foldl partialAt x).val‖ ≤
      B^(w.length+1) * w.length.factorial := by
  obtain ⟨r,hr,b,hb⟩ := (show Conv x.val from x.property)
  have hi (w : List ι) (d : ι →₀ ℕ) :
      ‖coeff d (w.foldl partialAt x).val‖ * r^(d.degree+w.length) * d.degree.factorial ≤
        b * (d.degree+w.length).factorial := by
    induction w using List.reverseRecOn generalizing d with
    | nil =>
      have h := hb {d}
      rw [Finset.sum_singleton] at h
      exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    | append_singleton w i ih =>
      let e := d + Finsupp.single i 1
      have he : e.degree = d.degree+1 := by rw [show e = d + _ from rfl,map_add,Finsupp.degree_single]
      have hle : (↑(d i+1) : ℝ) ≤ ↑(d.degree+1) :=
        Nat.cast_le.mpr (Nat.succ_le_succ (Finsupp.le_degree i d))
      have h := ih e
      rw [he,Nat.factorial_succ,Nat.cast_mul] at h
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
        List.length_singleton,partialAt,coeff_pderiv,norm_mul,← Nat.cast_succ,Complex.norm_natCast]
      rw [show d.degree+(w.length+1) = d.degree+1+w.length by omega]
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (pow_nonneg hr.le _))
        (Nat.cast_nonneg _)) ?_
      refine le_trans (le_of_eq ?_) h
      unfold e
      ring
  let B := max b r⁻¹
  have hB : 0 < B := lt_max_of_lt_right (inv_pos.mpr hr)
  refine ⟨B,hB,fun w => ?_⟩
  have h := hi w 0
  simp only [coeff_zero_eq_constantCoeff_apply,map_zero,zero_add,Nat.factorial_zero,
    Nat.cast_one,mul_one] at h
  calc
    _ ≤ b * w.length.factorial * (r⁻¹)^w.length := by
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hr _)]
      exact h
    _ ≤ B * w.length.factorial * B^w.length := mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
      (by positivity) (by positivity)
    _ = _ := by ring

def coordinate (T : Observation ι α) : Observation ι (α ⊕ convergent ι) where
  seed := Sum.elim T.seed (fun p => constantCoeff p.val)
  shift z i := Sum.map (fun y => T.shift y i) (fun p => partialAt p i) z
  row i := Sum.inl (T.row i)

variable {T : Observation ι α}

theorem coordinate_closed (h : Growth T) : Growth (coordinate T) := by
  rintro (z|p)
  · obtain ⟨b,hb,hz⟩ := h z
    refine ⟨b,hb,fun w => ?_⟩
    have he : w.foldl (coordinate T).shift (Sum.inl z) = Sum.inl (w.foldl T.shift z) := by
      clear hz
      induction w generalizing z with
      | nil => rfl
      | cons i w ih => exact ih (T.shift z i)
    rw [he]
    exact hz w
  obtain ⟨b,hb,hp⟩ := coordinate_growth p
  refine ⟨b,hb,fun w => ?_⟩
  have he : w.foldl (coordinate T).shift (Sum.inr p) = Sum.inr (w.foldl partialAt p) := by
    clear hp
    induction w generalizing p with
    | nil => rfl
    | cons i w ih => exact ih (partialAt p i)
  rw [he]
  exact hp w

variable [Fintype ι]

theorem coordinate_lift (T : Observation ι α) (a : Arc ι) (ha : IsLocalHom a) :
    (coordinate T).lift a = Sum.elim (T.lift a) (fun p => a p.val) := by
  apply ((coordinate T).controlled a).unique
  constructor
  · rintro (z|p)
    · exact (T.controlled a).1 z
    change PowerSeries.constantCoeff (a p.val) = constantCoeff p.val
    have hz : constantCoeff (p.val-C (constantCoeff p.val)) = 0 := by
      rw [map_sub,constantCoeff_C,sub_self]
    have he : PowerSeries.constantCoeff (a (p.val-C (constantCoeff p.val))) = 0 := by
      by_contra h
      have hu := isUnit_of_map_unit a _ (PowerSeries.isUnit_iff_constantCoeff.mpr
        (isUnit_iff_ne_zero.mpr h))
      rw [isUnit_iff_constantCoeff,hz] at hu
      exact not_isUnit_zero hu
    rw [map_sub,map_sub,show a (C (constantCoeff p.val)) = PowerSeries.C _ from a.commutes _,
      PowerSeries.constantCoeff_C,sub_eq_zero] at he
    exact he
  rintro (z|p)
  · exact (T.controlled a).2 z
  exact derivative_arc a ha p.val

theorem coordinate_includes (T : Observation ι α) : Includes (coordinate T) := by
  intro p hp
  exact ⟨Sum.inr ⟨p,hp⟩,fun a ha => by rw [coordinate_lift T a ha]; rfl⟩

theorem coordinate_jets {F : ι → Formal ι} (h : JetReading F T) :
    JetReading F (coordinate T) := by
  rintro (z|p)
  · obtain ⟨q,hq⟩ := h z
    exact ⟨q,fun b hb n hn => by rw [coordinate_lift T b hb]; exact hq b hb n hn⟩
  exact ⟨p.val,fun b hb _ _ => by rw [coordinate_lift T b hb]; rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing
end
