module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Basic
import Mathlib.Tactic

/-! Split the weighted expectation at an arbitrary family of exterior
bonds. The crossing bonds are not exposed at the cut. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score

open MeasureTheory ExternalField
open ShortArm.Flag (Bond axis draw bonds)
open Cut (mass outer)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {Λ U : Finset Site} {w : Profile N}
  {ψ : Pattern N Λ → ℝ} {B C D : Finset Bond}

theorem outer_sub (Λ U : Finset Site) : outer Λ U ⊆ bonds Λ :=
  Flag.bonds_mono Finset.sdiff_subset

theorem disjoint (Λ U : Finset Site) : Disjoint (outer Λ U) (bonds U) := by
  refine Finset.disjoint_left.mpr fun _ he hi => ?_
  exact (Finset.mem_sdiff.mp (Flag.mem_bonds.mp he).1).2 (Flag.mem_bonds.mp hi).1

theorem split (hψ : Continuous ψ) (hb : B ⊆ bonds Λ) (hc : C ⊆ bonds Λ)
    (hd : Disjoint B C) (G F : Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => G (A ∩ B) * F (A ∩ C)) =
      ∑ D ∈ B.powerset, G D * mass β a Λ w B D (fun σ => ψ σ * draw β C (axis a σ) F) := by
  have he (σ : Pattern N Λ) :
      ψ σ * Flag.test β a Λ (fun A => G (A ∩ B) * F (A ∩ C)) σ *
        Real.exp (action β Λ w 0 σ) =
      ∑ D ∈ B.powerset, G D * (ψ σ * draw β C (axis a σ) F * Flag.weight β B (axis a σ) D *
        Real.exp (action β Λ w 0 σ)) := by
    rw [Flag.test,Flag.draw_split_product hb hc hd,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold score
  simp only [he]
  rw [integral_finsetSum B.powerset fun D _ => (Cut.integrable_mass (F := fun σ => ψ σ * draw β C (axis a σ) F) β a w B D
    (hψ.mul (Flag.continuous_draw β a Λ C F))).const_mul (G D)]
  simp only [integral_const_mul,mass]

theorem outside (hψ : Continuous ψ) (hb : B ⊆ bonds Λ) (G : Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => G (A ∩ B)) =
      ∑ D ∈ B.powerset, G D * mass β a Λ w B D ψ := by
  simpa only [mul_one,Flag.draw_one] using split (a := a) (β := β) (w := w)
    hψ hb (Finset.empty_subset _) (by simp) G (fun _ => 1)

theorem selected (hψ : Continuous ψ) (hb : B ⊆ bonds Λ) (hD : D ⊆ B) :
    score β a Λ w ψ (record B D) = mass β a Λ w B D ψ := by
  unfold record
  have hs := outside (a := a) (β := β) (w := w) hψ hb
    (fun A => if A = D then (1:ℝ) else 0)
  simpa only [record,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_powerset,
    hD,ite_true] using hs

theorem localize (hψ : Continuous ψ) (hb : B ⊆ bonds Λ) (hc : C ⊆ bonds Λ)
    (hd : Disjoint B C) (hD : D ⊆ B) (F : Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => record B D A * F (A ∩ C)) =
      mass β a Λ w B D (fun σ => ψ σ * draw β C (axis a σ) F) := by
  have hs := split (a := a) (β := β) (w := w) hψ hb hc hd
    (fun A => if A = D then (1:ℝ) else 0) F
  simpa only [record,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_powerset,
    hD,ite_true] using hs

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score
