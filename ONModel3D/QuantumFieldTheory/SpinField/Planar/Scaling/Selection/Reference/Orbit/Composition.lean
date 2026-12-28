module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Block

/-! Composition and adjacent evaluations are continuous under degreewise bounded directional limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {p : ι → FormalMultilinearSeries ℝ X H} {P : FormalMultilinearSeries ℝ X H}
    {q : ι → FormalMultilinearSeries ℝ H G} {Q : FormalMultilinearSeries ℝ H G}

open FormalMultilinearSeries

theorem Converges.comp (hp : Converges l p P) (hq : Converges l q Q)
    (hb : BoundedCoeff l q) :
    Converges l (fun s => (q s).comp (p s)) (Q.comp P) := by
  intro k v
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
  refine tendsto_finsetSum _ fun c _ => Compare.moving_to hb (hq _ _) ?_
  exact tendsto_pi_nhds.mpr fun j => hp _ _

theorem Converges.linear (hp : Converges l p P) (L : H →L[ℝ] G) :
    Converges l (fun s => L.compFormalMultilinearSeries (p s))
      (L.compFormalMultilinearSeries P) :=
  fun k v => (L.continuous.tendsto _).comp (hp k v)

def pair (P : ℤ → FormalMultilinearSeries ℝ X H) (i : ℤ) :
    FormalMultilinearSeries ℝ X (H × H) :=
  fun k => (P i k).prod (P (i+1) k)

variable {r : ι → FormalMultilinearSeries ℝ X (Sequence H)}
    {u : ℤ → FormalMultilinearSeries ℝ X H}

/-- The two inputs of every nonlinear source have the same reference orbit. -/
theorem paired (h : ∀ i, Converges l (fun s => layer (r s) i) (u i)) (i : ℤ) :
    Converges l (fun s => adjacent (r s) i) (pair u i) :=
  fun k v => (h i k v).prodMk_nhds (h (i+1) k v)

theorem pair_comp (u : ℤ → FormalMultilinearSeries ℝ X H)
    (g : FormalMultilinearSeries ℝ X X) (i : ℤ) :
    pair (fun j => (u j).comp g) i = (pair u i).comp g := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  apply Prod.ext <;> simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply,
    pair,ContinuousMultilinearMap.prod_apply,Prod.fst_sum,Prod.snd_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
