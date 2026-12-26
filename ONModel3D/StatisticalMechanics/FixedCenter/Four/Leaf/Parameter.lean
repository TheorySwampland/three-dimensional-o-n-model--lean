module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Series

/-! Dependence of angular means and response coefficients on the input
graph, including points at which a terminal strength vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

open Five.Angular (atom Flow)
open Arrow (avg mean total cov load)
open Moderate.Exchange (tableRatio)

variable [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {f g : Flow E → ℝ} {X : Type*} [TopologicalSpace X] {x : X}
  {J t : X → E → ℝ}

omit [DecidableEq V] in
theorem continuous_Z (u v : E → V) :
    Continuous (fun p : (E → ℝ) × (E → ℝ) => Z u v p.1 p.2 1) := by
  classical
  have hf : Admissible u v (fun _ => 1) := fun _ hJ => Arrow.moment_const u v hJ 0 1
  refine hf.continuous.congr fun p => ?_
  simp only [mul_one, (Arrow.hasSum_atom u v p.1 p.2).tsum_eq]

theorem Admissible.avg_cont (hf : Admissible u v f)
    (hj : ContinuousAt J x) (ht : ContinuousAt t x) (hp : ∀ e, 0 ≤ J x e) :
    ContinuousAt (fun y => avg u v (J y) (t y) f) x := by
  have he (y : X) : avg u v (J y) (t y) f =
      (∑' m, atom u v (J y) (t y) m * f m) / Z u v (J y) (t y) 1 := by
    rw [avg, ← tsum_div_const]
    exact tsum_congr fun m => by rw [Arrow.law_eq, div_mul_eq_mul_div]
  simp_rw [he]
  exact (hf.continuous.continuousAt.comp (hj.prodMk_nhds ht)).div
    ((continuous_Z u v).continuousAt.comp (hj.prodMk_nhds ht)) (Arrow.Z_pos u v hp _).ne'

theorem continuousAt_mean (u v : E → V) (e : E)
    (hj : ContinuousAt J x) (ht : ContinuousAt t x) (hp : ∀ e, 0 ≤ J x e) :
    ContinuousAt (fun y => mean u v (J y) (t y) e) x :=
  Admissible.avg_cont (f := fun m => total m e) (fun _ h => Arrow.moment_total u v h 0 e)
    hj ht hp

theorem continuousAt_cov (u v : E → V) (r : E → ℝ) (e : E)
    (hj : ContinuousAt J x) (ht : ContinuousAt t x) (hp : ∀ e, 0 ≤ J x e) :
    ContinuousAt (fun y => cov u v (J y) (t y) (fun m => total m e) (load r)) x := by
  have hf : Admissible u v (fun m => (total m e : ℝ) * load r m) :=
    fun _ h => Arrow.moment_total_load u v h 0 r e
  have hg : Admissible u v (load r) := fun _ h => Arrow.moment_load u v h 0 r
  exact (hf.avg_cont hj ht hp).sub ((continuousAt_mean u v e hj ht hp).mul
    (hg.avg_cont hj ht hp))

omit [DecidableEq V] in
theorem continuousAt_F (u v : E → V)
    (hj : ContinuousAt J x) (ht : ContinuousAt t x) (hp : ∀ e, 0 ≤ J x e) :
    ContinuousAt (fun y => F u v (J y) (t y) 1) x :=
  ((continuous_Z u v).continuousAt.comp (hj.prodMk_nhds ht)).log (Arrow.Z_pos u v hp _).ne'

omit [DecidableEq V] in
theorem continuousAt_tableGain (u v : E → V)
    (hj : ContinuousAt J x) (ht : ContinuousAt t x) (hp : ∀ e, 0 ≤ J x e) :
    ContinuousAt (fun y => tableGain u v (J y) (t y) 1) x := by
  have he (y : X) : tableGain u v (J y) (t y) 1 =
      Real.log (Z u v (J y) (t y) 1 / Z u v (J y) 0 1) := by
    rw [Five.Angular.Z_zero, Z, mul_div_cancel_left₀ _ (Moderate.Coupling.tableSum_pos _).ne']
    rfl
  simp_rw [he]
  exact (((continuous_Z u v).continuousAt.comp (hj.prodMk_nhds ht)).div
    ((continuous_Z u v).continuousAt.comp (hj.prodMk_nhds continuousAt_const))
    (Arrow.Z_pos u v hp 0).ne').log (div_pos (Arrow.Z_pos u v hp _) (Arrow.Z_pos u v hp _)).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
