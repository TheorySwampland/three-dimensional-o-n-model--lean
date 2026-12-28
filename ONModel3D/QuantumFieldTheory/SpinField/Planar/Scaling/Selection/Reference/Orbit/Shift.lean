module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Unique

/-! Equivariance of the limiting two-sided orbit under the detector step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}
    {z w : ℤ → H}

variable {p q : ℤ → FormalMultilinearSeries ℝ X H}
    {Q : FormalMultilinearSeries ℝ (H × H) G}

open FormalMultilinearSeries

theorem observe_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : H →L[ℝ] Y) (p : FormalMultilinearSeries ℝ X H)
    (g : FormalMultilinearSeries ℝ X X) :
    D.compFormalMultilinearSeries (p.comp g) = (D.compFormalMultilinearSeries p).comp g := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',FormalMultilinearSeries.comp,
    _root_.sum_apply,map_sum,compAlongComposition_apply]

theorem Solves.compose (hp : Solves L R Q p) (g : FormalMultilinearSeries ℝ X X) :
    Solves L R Q (fun i => (p i).comp g) := by
  have hg : Growth (pure ()) (fun _ (_ : ℤ) => g) := fun _ => Mild.const _ _
  refine ⟨hg.comp hp.growth,fun i k v => ?_⟩
  rw [pair_comp,← comp_assoc]
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,compAlongComposition_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simpa only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply] using
    hp.equation i c.length (g.applyComposition c v)

/-- Time translation of the limiting orbit is exactly formal
substitution by its next detector reading. -/
theorem Solves.shift_eq (hp : Solves L R Q p) (hm : Right M)
    (hD : ∀ x, D (M.anchor x) = x) (hρ : 0 < ρ) (hK : 0 ≤ K) (h₁ : Q 1 = 0)
    (hc : D.compFormalMultilinearSeries (p 0) = FormalMultilinearSeries.id ℝ X 0)
    (hz : p 1 0 = 0) (i : ℤ) :
    p (i+1) = (p i).comp (D.compFormalMultilinearSeries (p 1)) := by
  let g := D.compFormalMultilinearSeries (p 1)
  refine congrFun (hp.shift.unique (hp.compose g) hm hD hρ hK h₁ ?_) i
  rw [observe_comp,hc,zero_add]
  exact (id_comp' g 0 0 (by
    simp only [g,ContinuousLinearMap.compFormalMultilinearSeries_apply',hz,_root_.zero_apply,
      map_zero])).symm

theorem Solves.linear (hp : Solves L R Q p) (hm : Right M)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (h₁ : Q 1 = 0) (i : ℤ) : p i 1 = p 0 1 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have he (j : ℤ) : R (p (j+1) 1 v) = L (p j 1 v) := by
    rw [← sub_eq_zero,hp.equation,comp_coeff_one,h₁,_root_.zero_apply]
  have h := neutral hm hρ hK (hp.column v) he
  exact (h i).trans (h 0).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
