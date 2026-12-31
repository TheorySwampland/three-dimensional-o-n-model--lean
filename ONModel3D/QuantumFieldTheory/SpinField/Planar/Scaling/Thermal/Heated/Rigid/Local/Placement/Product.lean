module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Pieces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement

/-! Three separated predictions at a common radius. The bond window may
also carry the constant function, giving the unmarked estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress
open Stress.Fixed (Observable)
open NonGaussian (betaChi)
open Truncate (high Strong high_nonneg)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β M N A B : ℝ} {r R : ℕ} {x y z : Site} {l : Observable → ℝ}
    {X Y H : Observable}

def term (x y z : Site) (X Y H : Observable) : Observable :=
  fun σ => X (moveSpin x σ) * Y (moveSpin y σ) * H (moveSpin z σ)

theorem term_continuous (x y z : Site) (hX : Continuous X) (hY : Continuous Y)
    (hH : Continuous H) : Continuous (term x y z X Y H) :=
  ((hX.comp (continuous_move _)).mul (hY.comp (continuous_move _))).mul (hH.comp (continuous_move _))

structure Price (β : ℝ) (r : ℕ) (X : Observable) (A : ℝ) : Prop where
  cont : Continuous X
  localize : DependsOn X (box r : Set Site)
  bound : high β 128 X r ≤ A

theorem Price.nonneg (h : Price β r X A) : 0 ≤ A := (high_nonneg ..).trans h.bound

def Product (β : ℝ) (r : ℕ) (x y z : Site) (l : Observable → ℝ) (N : ℝ) : Prop :=
  ∀ {X Y H : Observable} {A B D : ℝ}, Price β r X A → Price β r Y B → Price β r H D →
    |l (term x y z X Y H)| ≤ N*A*B*D

theorem product_bound :
    ∃ C > (0:ℝ), ∀ β ∈ Set.Icc 0 betaChi, ∀ R : ℕ, 0 < R →
      ∀ l M, 0 ≤ M → Reader β R l → Strong β 128 l R M →
      ∀ r x y z, Inside R R (Mark.centers x y z) (fun _ => r) → Product β r x y z l (C*M) := by
  obtain ⟨C,hC,hp⟩ := Higher.pieces
  have hc := zero_lt_one.trans_le hC
  refine ⟨C^3,by positivity,?_⟩
  intro β hβ R hR l M hM hl hm r x y z hz X Y H A B D hX hY hH
  let F : Option Bool → Observable := fun i => i.elim H (fun t => if t then X else Y)
  have hf (i : Option Bool) : Continuous (F i) := by
    rcases i with _ | t <;> try cases t
    · exact hH.cont
    · exact hY.cont
    · exact hX.cont
  have hd (i : Option Bool) : DependsOn (F i) (box r : Set Site) := by
    rcases i with _ | t <;> try cases t
    · exact hH.localize
    · exact hY.localize
    · exact hX.localize
  have hu := hp β hβ R R l M 128 (by decide) hR hM hl hm _ _ _ F hz hf hd
  have he (σ) : (∏ i, F i (moveSpin (Mark.centers x y z i) σ)) = term x y z X Y H σ := by
    rw [Fintype.prod_option,Fintype.prod_bool,mul_comm]
    rfl
  simp only [he,Fintype.prod_option,Fintype.prod_bool] at hu
  refine hu.trans ?_
  change M * (C * high β 128 H r * (C * high β 128 X r * (C * high β 128 Y r))) ≤ _
  have ha := hX.nonneg
  have hb := hY.nonneg
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hX.bound (by positivity : 0 ≤ C^3*M))
    hY.bound (high_nonneg ..) (by positivity)) hH.bound (high_nonneg ..) (by positivity))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
end
