module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Drift
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Transfer a displacement of the insertion to the two magnetic
arguments and to the remote test. The latter still annihilates errors
of prediction in any wall lying one step inside the allowed region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open PhaseDiagram Direction Determinant Filter
open Synchronous (Reading E)
open Line (moveBy moveBy_add mean_move)
open QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement renaming step → axisStep

def drift (L : Test) (d : Fin 3) : Test := L.comp (moveBy (axisStep d)) - L

theorem drift_apply (L : Test) (d : Fin 3) (X : Reading) :
    drift L d X = L (moveBy (axisStep d) X) - L X := rfl

theorem move_mul (a : Site) (X Y : Reading) : moveBy a (X*Y) = moveBy a X * moveBy a Y := rfl

theorem drift_triple (L : Test) (d : Fin 3) (X : Reading) (a : ℝ) (y x z : Site) :
    triple (drift L d) X a [] [] [] y x z =
      triple L X a [] [] [] (y + axisStep d) (x + axisStep d) (z + axisStep d) -
        triple L X a [] [] [] y x z := by
  simp only [triple,drift_apply,move_mul,← moveBy_add,Finset.sum_sub_distrib,
    add_comm (axisStep d)]

structure Motion (β : ℝ) (T : Finset Site) (L : Test) (ν : Direction.Law) (p R : ℕ) (C : ℝ) :
    Prop where
  base : Observer β T L ν p C
  shifted : ∀ d, Observer β T (drift L d) ν p (C / (R:ℝ))

variable {β C : ℝ} {T A : Finset Site} {L : Test} {p R : ℕ}
    {ν : Direction.Law} {F : Frame}

private theorem move_outside {V : Reading} (hV : DependsOn V (A : Set Site)ᶜ) (a : Site) :
    DependsOn (moveBy a V) (move a A : Set Site)ᶜ := by
  intro σ τ h
  exact hV fun z hz => h _ (fun h₁ => hz ((mem_move a z).mp h₁))

theorem Motion.of_bound (h : Observer β T L ν p C)
    (hbig : Observer β (neighborhood T) L ν p C)
    (hd : ∀ d : Fin 3, ∀ V : Reading, DependsOn V (T : Set Site) →
      |L (moveBy (axisStep d) V) - L V| ≤ C / (R:ℝ) * moment ν p V) :
    Motion β T L ν p R C := by
  refine ⟨h,fun d => ⟨div_nonneg h.nonneg (by positivity),hd d,?_⟩⟩
  intro A hA U W hW
  have ha : move (axisStep d) A ⊆ neighborhood T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    change axisStep d + v ∈ neighborhood T
    rw [add_comm]
    exact (endpoints_mem (e := (v,d)) (mem_incident.mpr (.inl (hA hv)))).2
  rw [drift_apply,drift_apply,move_mul,move_mul,Moment.move_predict,
    hbig.replace ha _ _ (move_outside hW _),h.replace hA _ _ hW]

theorem Motion.ordinary (hβ : 0 ≤ β) (T : Finset Site) (hp : 1 ≤ p) (hc : 1 ≤ C) :
    Motion β T (E (XY.freeState β)) (XY.freeState β) p R C := by
  apply of_bound (Step.ordinary _ _ hp hc) (Step.ordinary _ _ hp hc)
  intro d V _
  rw [mean_move (XY.freeState_stationary hβ),sub_self,abs_zero]
  exact mul_nonneg (div_nonneg (zero_le_one.trans hc) (by positivity)) ENNReal.toReal_nonneg

theorem Motion.remote {U : Finset Site} (hT : neighborhood T ⊆ U)
    (hY : DependsOn F.Y (U : Set Site)ᶜ) (hc : 0 ≤ C)
    (hb : ∀ V : Reading, DependsOn V (U : Set Site) → |F.ell β V| ≤ C * moment ν p V)
    (hd : ∀ d : Fin 3, ∀ V : Reading, DependsOn V (U : Set Site) →
      |F.ell β (moveBy (Pi.single d 1) V) - F.ell β V| ≤
        C / (R:ℝ) * moment ν p V) :
    Motion β T (functional F β) ν p R (max 1 C) := by
  have hs := (subset_neighborhood T).trans hT
  have hh (V : Finset Site) (hv : V ⊆ U) : Observer β V (functional F β) ν p (max 1 C) := by
    refine Step.remote (hY.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hv)))
      (hc.trans (le_max_right ..)) ?_
    intro X hx
    exact (hb X (hx.mono (Finset.coe_subset.mpr hv))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg)
  apply of_bound (hh _ hs) (hh _ hT)
  intro d V hv
  exact (hd d V (hv.mono (Finset.coe_subset.mpr hs))).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..)
      (by positivity)) ENNReal.toReal_nonneg)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
