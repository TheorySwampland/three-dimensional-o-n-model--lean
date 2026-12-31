module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Observer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two auxiliary boxes leaving a narrow vertical interval.
A probe between them either clears the original pair or has
a vertical gap exceeding sixteen times its price radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical

open QFTInfra.Foundation Critical Filter NonGaussian Metric
open Selection.Network.Eliminate.Origin.Cap.Traction (Dual)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open MeasureTheory (ProbabilityMeasure)

variable {s d r ρ L B : ℝ} {y : Point 2}

private theorem near_line (h : dist y (s • QFTInfra.CFT.axis 2) ≤ B) (k : Fin 3) (hk : k ≠ 2) :
    ‖y k‖ ≤ B := by
  rw [dist_eq_norm] at h
  simpa [QFTInfra.CFT.axis,hk] using (norm_le_pi_norm (y - s • QFTInfra.CFT.axis 2) k).trans h

private theorem interval (hs : 0 < s) (hr : 0 < r) (hp : 0 < ρ)
    (hL : 10*r ≤ L) (hB : 10*r ≤ 2*s-B)
    (h₁ : L+10*ρ < ‖y‖) (h₂ : 2*s-B+10*ρ < dist y ((2*s) • QFTInfra.CFT.axis 2))
    (hy : dist y (s • QFTInfra.CFT.axis 2) ≤ 10*(r+ρ)) :
    L+10*ρ < y 2 ∧ y 2 < B-10*ρ := by
  have hh := abs_le.mp ((Cylinder.offset_le s y).trans hy)
  constructor
  · by_contra! he
    refine h₁.not_ge ((pi_norm_le_iff_of_nonneg (by linarith only [hL,hp,hr])).mpr fun k => ?_)
    by_cases hk : k = 2
    · subst k
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith only [hL,hh.1,hs],he⟩
    exact (near_line hy k hk).trans (by linarith only [hL])
  · by_contra! he
    rw [dist_eq_norm] at h₂
    refine h₂.not_ge ((pi_norm_le_iff_of_nonneg (by linarith only [hB,hp,hr])).mpr fun k => ?_)
    by_cases hk : k = 2
    · subst k
      rw [Pi.sub_apply,Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_same,smul_eq_mul,mul_one,Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith only [he,hB,hh.2,hs]
    rw [Pi.sub_apply,Pi.smul_apply,QFTInfra.CFT.axis,Pi.single_eq_of_ne hk,smul_zero,sub_zero]
    exact (near_line hy k hk).trans (by linarith only [hB])

def Window (s d L B : ℝ) : Prop :=
  (L = s-2*d ∧ B = s-d/2) ∨ (L = s+d/2 ∧ B = s+2*d)

theorem Window.bounds (h : Window s d L B) (_hs : 0 < s) (hd : 0 < d) (hd' : d ≤ s/50) :
    s/2 < L ∧ s/2 < 2*s-B := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith

theorem Window.free (h₁ : L < y 2) (h₂ : y 2 < B) :
    Dual.Free (L/10) ((2*s-B)/10) ((2*s) • QFTInfra.CFT.axis 2) y := by
  have hl : |y 2| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 2
  have hu := Cylinder.offset_le (2*s) y
  constructor
  · linarith only [h₁,hl,le_abs_self (y 2)]
  linarith only [h₂,hu,neg_le_abs (y 2-2*s)]

theorem Window.gap (h : Window s d L B) (hs : 0 < s) (hd : 0 < d) (hd' : d ≤ s/50)
    (hr : 0 < r) (hr' : r < s/100) (hp : 0 < ρ)
    (h₁ : 10*(L/10+ρ) < ‖y‖) (h₂ : 10*((2*s-B)/10+ρ) < dist y ((2*s) • QFTInfra.CFT.axis 2))
    (hy : dist y (s • QFTInfra.CFT.axis 2) ≤ 10*(r+ρ)) :
    16*ρ < |y 2-s| ∧ |y 2-s| < s/10 := by
  have hb := h.bounds hs hd hd'
  have hi := interval (L := L) (B := B) hs hr hp
    (by linarith only [hb.1,hr',hs]) (by linarith only [hb.2,hr',hs])
    (by linarith only [h₁]) (by linarith only [h₂]) hy
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [abs_of_neg (by linarith only [hi.2,hd,hp] : y 2-s < 0)]
    constructor <;> linarith only [hi.1,hi.2,hd,hd',hp]
  rw [abs_of_pos (by linarith only [hi.1,hd,hp] : 0 < y 2-s)]
  constructor <;> linarith only [hi.1,hi.2,hd,hd',hp]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {hν : IsFreeBoundaryState betaChi ν} {Λ : Table →ₗ[ℝ] ℝ}

def PricedAt (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (s : ℝ) (Λ : Table →ₗ[ℝ] ℝ) : Prop :=
  ∃ K ≥ (1:ℝ), ∀ {v : Point 2} {ρ M : ℝ} {Z : Table}, 0 < ρ →
    Z ∈ Clean (ball 0 ρ) → 16*ρ < |v 2-s| → |v 2-s| < s/10 →
    Priced hν F p Q Z ρ M → |Λ (Table.place v Z)| ≤ K*M

theorem PricedAt.refit {b : ℝ} (h : PricedAt hν F p Q s Λ)
    (ho : Dual hν F p Q b r (s • QFTInfra.CFT.axis 2) Λ) (hQ : Q ∈ clusterLaws ν F p)
    (hs : 0 < s) (hb : b < s/20) (hr : 0 < r) (hr' : r < s/100)
    (hd : 0 < d) (hd' : d ≤ s/50) (hw : Window s d L B) :
    Dual hν F p Q (L/10) ((2*s-B)/10) ((2*s) • QFTInfra.CFT.axis 2) Λ := by
  obtain ⟨K,hK,hp⟩ := h
  refine ⟨fun M hM => ?_⟩
  obtain ⟨A,_,ha⟩ := ho.bound M hM
  refine ⟨max K A,le_max_of_le_left hK,?_⟩
  intro v ρ P Z hρ hZ h₁ h₂ h₃ hP
  have hn := hP.nonneg hQ hρ.le
  by_cases hy : 10*(r+ρ) < dist v (s • QFTInfra.CFT.axis 2)
  · have hv : 10*(b+ρ) < ‖v‖ := by linarith only [h₁,hb,(hw.bounds hs hd hd').1]
    exact (ha hρ hZ hv hy h₃ hP).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hn)
  have hv := hw.gap hs hd hd' hr hr' hρ h₁ h₂ (not_lt.mp hy)
  exact (hp hρ hZ hv.1 hv.2 hP).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical
end
