module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.TwoRoots
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.HeightLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.LastGap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Roots

/-! The second use of the interval argument in continuity/sphere.md,
lines 74–92. For a normalized zonal polynomial the two highest zeros
give a forbidden open interval of maximizing lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The positive coefficient in the zonal identity of sphere.md (3).
It can depend on the state. -/
def PositiveReading (β : ℝ) (j : Fin N) (P : Polynomial ℝ) : Prop :=
  ∀ ν : Family N β, 0 < radius ν → ∃ a : ℝ, 0 < a ∧
    reading j P ν = a * P.eval (coord j ν / radius ν)

/-- Availability of arbitrarily high degrees in the zonal identity. -/
def HighReadings (β : ℝ) (j : Fin N) : Prop :=
  ∀ L : ℕ, ∃ P : Polynomial ℝ, L < P.natDegree ∧ P.eval 1 = 1 ∧
    (∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree →
      (∫ t, P.eval t * Q.eval t ∂heightLaw j) = 0) ∧ PositiveReading β j P

theorem HighReadings.gap (hh : HighReadings β j) (hij : i ≠ j) {c : ℝ} (hc : c < 1) :
    ∃ (P : Polynomial ℝ) (z w : ℝ), PositiveReading β j P ∧ P.eval 1 = 1 ∧
      c < z ∧ z < w ∧ w < 1 ∧ P.eval z = 0 ∧ ∀ t ∈ Ioo z w, P.eval t < 0 := by
  have hs := ae_heightLaw j
  have hp := heightLaw_pos hij.symm
  obtain ⟨L,hL⟩ := eventually_two_roots hs hp hc
  obtain ⟨P,hP,h₁,ho,hr⟩ := hh L
  have hn : P ≠ 0 := by rintro rfl; simp at h₁
  obtain ⟨hk,hi⟩ := roots_of_orthogonal hs hp hn ho
  obtain ⟨z,w,hz,hw,hw₁,he,_,ht⟩ := exists_last_gap h₁ hk hi (hL P hP hk ho)
  exact ⟨P,z,w,hr,h₁,hz,hw,hw₁,he,ht⟩

variable [CompactSpace (Family N β)]

theorem HasMarks.no_interval (hm : HasMarks β i j) (hij : i ≠ j)
    (hh : HighReadings β j) (hpos : 0 < spontaneousMagnetization N β)
    {d : ℝ} (hd : d < spontaneousMagnetization N β)
    (hi : Ico d (spontaneousMagnetization N β) ⊆ range (radius (N := N) (β := β))) : False := by
  let m := spontaneousMagnetization N β
  have hm₀ : 0 < m := hpos
  obtain ⟨P,z,w,hP,h₁,hz,hzw,hw,he,ht⟩ := hh.gap hij
    (max_lt zero_lt_one ((div_lt_one hm₀).mpr hd))
  have hz₀ : 0 < z := (max_lt_iff.mp hz).1
  have hw₀ := hz₀.trans hzw
  let b := z * m
  have hb₀ : 0 < b := mul_pos hz₀ hm₀
  have hb : b < m := mul_lt_of_lt_one_left hm₀ (hzw.trans hw)
  have hdb : d < b := (div_lt_iff₀ hm₀).mp (max_lt_iff.mp hz).2
  obtain ⟨ρ,hρ⟩ := hi (show b ∈ Ico d m from ⟨hdb.le,hb⟩)
  obtain ⟨q,hq,_,hr⟩ := exists_aligned hij ρ hb₀.le hρ.ge
  have hrq : radius q = b := hr.trans hρ
  obtain ⟨a,ha,haq⟩ := hP q (hb₀.trans_eq hrq.symm)
  rw [hq,hrq,div_self hb₀.ne',h₁,mul_one] at haq
  have hmax (ν : Family N β) (hν : coord j ν = b) (hrν : radius ν = m) : reading j P ν = 0 := by
    obtain ⟨u,_,hu⟩ := hP ν (hm₀.trans_eq hrν.symm)
    rw [hu,hν,hrν,show b/m = z from mul_div_cancel_right₀ z hm₀.ne',he,mul_zero]
  obtain ⟨D,hD,hI⟩ := hm.interval hij hb₀.le hq (ha.trans_eq haq.symm) hmax
  have hbw : b/w < m := (div_lt_iff₀ hw₀).mpr (by
    rw [mul_comm m w]; exact mul_lt_mul_of_pos_right hzw hm₀)
  obtain ⟨l,hl,hlm⟩ := exists_between (max_lt hD hbw)
  obtain ⟨hlD,hlw⟩ := max_lt_iff.mp hl
  have hl₀ : 0 < l := (div_pos hb₀ hw₀).trans hlw
  obtain ⟨x,hx,ν,hν,hopt,hxν,hrν⟩ := hI l ⟨hlD.le,hlm⟩
  have hzl : z < b/l := (lt_div_iff₀ hl₀).mpr (mul_lt_mul_of_pos_left hlm hz₀)
  have hlw' : b/l < w := (div_lt_iff₀ hl₀).mpr (by
    rw [mul_comm w l]; exact (div_lt_iff₀ hw₀).mp hlw)
  obtain ⟨a',ha',he'⟩ := hP ν (hl₀.trans_eq hrν.symm)
  rw [hν,hrν] at he'
  have hneg : reading j P ν < 0 := he'.trans_lt (mul_neg_of_pos_of_neg ha' (ht _ ⟨hzl,hlw'⟩))
  obtain ⟨σ,hσ,hxσ,hrσ⟩ := endpoint hij hb₀.le hb.le
  have hle := le_constrained (coord_continuous i) (coord_continuous j)
    (reading_continuous j P) hσ x
  rw [← hopt,hxσ,hmax σ hσ hrσ,add_zero,hxν,hrν] at hle
  have hsqrt : Real.sqrt (l^2-b^2) ≤ Real.sqrt (m^2-b^2) :=
    Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ hl₀.le hlm.le 2) _)
  exact (add_lt_of_neg_right _ hneg).not_ge
    (hle.trans' (mul_le_mul_of_nonneg_left hsqrt hx.le))

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
