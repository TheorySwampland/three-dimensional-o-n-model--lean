module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Recipe

/-! Stamp each microscopic coefficient by the sites carrying a
menu entry. All remaining sites have their actual background
letter graphs and do not yet count as visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Finset
open Acceleration.Start (Source deposit)

variable {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0})

def polynomial (c : ↥X → A) : FormalMultilinearSeries ℝ V (N (Mark F u r X)) := fun l =>
  ∑ y : ↥(X.powersetCard l), (stamp F u r X y.val).compContinuousMultilinearMap
    (assigned S J U (mem_powersetCard.mp y.property).1 (mem_powersetCard.mp y.property).2 c)

theorem polynomial_mem (c : ↥X → A) (v : Fin l → V) :
    polynomial S J U c l v ∈ flag F u r X l := by
  rw [polynomial,_root_.sum_apply]
  exact (flag _ _ _ _ _).sum_mem fun y _ => stamp_mem (mem_powersetCard.mp y.property).2.le _

theorem stamp_include (hy : Y ⊆ X) (μ : Space F u r Y) :
    stamp F u r X Y (includeCell F r le_rfl hy μ) = embed F u r X (deposit F u r hy μ) := by
  simp only [stamp,includeCell,embed,deposit,N.reindex_comp]
  rfl

theorem polynomial_sum [Fintype A] (v : Fin l → V)
    (hj : ∀ x v, ∑ a, J x a v = S.column x v)
    (hg : ∀ x, ∑ a, U x a = point θ (unit F (r/2) r {0})) :
    ∑ c : ↥X → A, polynomial S J U c l v = embed F u r X (S.seed X l v) := by
  simp only [polynomial,Source.seed,_root_.sum_apply,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let hy := (mem_powersetCard.mp y.property).1
  let h := (mem_powersetCard.mp y.property).2
  change ∑ c : ↥X → A, stamp F u r X y.val (assigned S J U hy h c v) = _
  rw [← map_sum,assigned_sum _ _ _ hy h v hj hg,stamp_include]
  rfl

def initial (c : ↥X → A) : Inputs V (N (Mark F u r X)) :=
  fun l m => if m = 0 then polynomial S J U c l else 0

variable (D : Bare F u r X η θ B)

theorem initial_registered (c : ↥X → A) :
    Registered (D.recipe S) (initial S J U c) X.card (flag F u r X) := by
  refine D.registered S fun l m v => ?_
  unfold initial
  split
  · exact flag_mono (Nat.le_add_right _ _) (polynomial_mem S J U c v)
  · exact (flag _ _ _ _ _).zero_mem

theorem initial_clears [Fintype A] (hj : ∀ x v, ∑ a, J x a v = S.column x v)
    (hg : ∀ x, ∑ a, U x a = point θ (unit F (r/2) r {0})) :
    Clears (initial S J U) (D.recipe S) := by
  intro l m v
  by_cases h : m = 0
  · simp only [initial,ite_eq_left h]
    exact polynomial_sum S J U v hj hg
  · simp only [initial,ite_eq_right h,_root_.zero_apply,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
