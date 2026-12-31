module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Price

/-! Project a leg to the sign character of one axis. Each of the eight terms
uses the same thermal row and the same outer normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

def sign (j : Fin 3) (g : Flip) : ℝ := if g j then -1 else 1

theorem sign_abs (j : Fin 3) (g : Flip) : |sign j g| = 1 := by
  unfold sign
  split <;> simp

def projection (j : Fin 3) (F : Flip → Observable → ℝ) (X : Observable) :=
  ∑ g, sign j g * F g X

theorem projection_reader {F : Flip → Observable → ℝ} (j : Fin 3)
    (h : ∀ g, Reader β R (F g)) : Reader β R (projection j F) where
  add X Y hX hY := by simp only [projection,fun g => (h g).add X Y hX hY,mul_add,Finset.sum_add_distrib]
  smul a X hX := by
    rw [projection,projection,Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [(h g).smul a X hX,mul_left_comm]
  update Λ hΛ X hX := by simp only [projection,fun g => (h g).update Λ hΛ X hX]

theorem projection_strong {F : Flip → Observable → ℝ} (j : Fin 3)
    (h : ∀ g, Strong β 128 (F g) R C) : Strong β 128 (projection j F) R (8*C) := by
  intro X hX hd
  unfold projection
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Flip, C * high β 128 X R := Finset.sum_le_sum fun g _ => by
      rw [abs_mul,sign_abs,one_mul]
      exact h g X hX hd
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,show Fintype.card Flip = 8 by decide,
      nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]

theorem projection_real {F : Flip → Observable → ℝ} (j : Fin 3)
    (h : ∀ g, Axial.RealPart (F g)) : Axial.RealPart (projection j F) := by
  intro w hw t q
  exact Finset.sum_eq_zero fun g _ => by rw [h g w hw t q,mul_zero]

private def switch (h : Flip) : Equiv.Perm Flip where
  toFun := Flip.join h
  invFun := Flip.join h
  left_inv g := by funext i; cases ha : h i <;> cases hb : g i <;> simp [Flip.join,ha,hb]
  right_inv g := by funext i; cases ha : h i <;> cases hb : g i <;> simp [Flip.join,ha,hb]

theorem projection_alternating (j : Fin 3) (l : Observable → ℝ) (z y : Site) :
    Axial.Alternating j (projection j (oriented l z y)) := by
  intro k hj X _
  let h := Axial.rotation k
  have hs (g : Flip) : sign j (switch h g) = -sign j g := by
    cases hg : g j <;> simp [sign,switch,h,Flip.join,Axial.rotation,hj,hg]
  have he (g : Flip) : oriented l z y g (fun σ => X (σ ∘ h.act)) =
      oriented l z y (switch h g) X := by
    unfold oriented
    congr 1
    funext σ
    apply congrArg X
    funext u
    exact congrArg σ (Flip.act_join g h u).symm |>.trans (by
      have hcomm : Flip.join g h = Flip.join h g := by
        funext i
        cases hg : g i <;> cases hh : h i <;> simp [Flip.join,hg,hh]
      rw [hcomm]
      rfl)
  rw [projection,projection,← Equiv.sum_comp (switch h)
    (fun g => sign j g * oriented l z y g X),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun g _ => by rw [he,hs,neg_mul,neg_neg]

namespace Sequence

def baseLeg (s : Sequence ν) (i : ℕ) (z y : Site) (g : Flip) :=
  oriented (mean (s.law i)) z y g

def outerLeg (s : Sequence ν) (i : ℕ) (z y : Site) (g : Flip) :=
  oriented (s.l i) z y g

def signedLeg (s : Sequence ν) (i : ℕ) (z y : Site) (j : Fin 3) (b : ℝ) :=
  projection j (fun g => s.outerLeg i z y g - b • s.baseLeg i z y g)

theorem signedLeg_alternating (s : Sequence ν) (i : ℕ) (z y : Site) (j : Fin 3) (b : ℝ) :
    Axial.Alternating j (s.signedLeg i z y j b) :=
  projection_alternating j (s.l i - b • mean (s.law i)) z y

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
