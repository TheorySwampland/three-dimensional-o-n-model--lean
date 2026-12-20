module

public import ONModel3D.StatisticalMechanics.LeeYang.Wave
public import ONModel3D.StatisticalMechanics.LeeYang.Joint

/-! Joint continuity of the finite wave evolution in the input family,
direction and two real parameters, continuity/cone-heat.md, lines 51–56
and 89. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ}
    {A : Type*} [TopologicalSpace A] {F : A → MvPolynomial ι ℝ}
    {B : A → ι → ℝ} {U T : A → ℝ}

private theorem continuous_step (s : ι) (v : E → ι → ℝ)
    (hh : ∀ t, (F t).IsHomogeneous d)
    (hc : Continuous (fun p : A × (ι → ℝ) => eval p.2 (F p.1)))
    (hb : Continuous B) (hu : Continuous U) :
    Continuous (fun p : A × (ι → ℝ) => eval p.2 (step s (B p.1) v (U p.1) (F p.1))) := by
  have hdir (W : A → ι → ℝ) (hw : Continuous W) :
      Continuous (fun p : A × (ι → ℝ) => eval p.2 (dir (W p.1) (dir (W p.1) (F p.1)))) :=
    continuous_dir (F := fun a => dir (W a) (F a)) (fun a => dir_homogeneous _ (hh a))
      (continuous_dir hh hc hw) hw
  have hs : Continuous (fun p : A × (ι → ℝ) => p.2 s) :=
    (continuous_apply s).comp continuous_snd
  have hU : Continuous (fun p : A × (ι → ℝ) => 1 + U p.1) :=
    continuous_const.add (hu.comp continuous_fst)
  simp only [step, wave, map_mul, map_neg, map_pow, eval_X, map_sub, eval_C, map_sum]
  exact (hs.pow 2).neg.mul ((hU.mul (hdir B hb)).sub
    (continuous_finsetSum _ fun i _ => hdir (fun _ => v i) continuous_const))

theorem continuous_evolve (s : ι) (v : E → ι → ℝ) (hd : 2 ≤ d)
    (hh : ∀ t, (F t).IsHomogeneous d)
    (hc : Continuous (fun p : A × (ι → ℝ) => eval p.2 (F p.1)))
    (hb : Continuous B) (hu : Continuous U) (ht : Continuous T) :
    Continuous (fun p : A × (ι → ℝ) =>
      eval p.2 (evolve d s (B p.1) v (U p.1) (T p.1) (F p.1))) := by
  have hi (n : ℕ) : Continuous (fun p : A × (ι → ℝ) =>
      eval p.2 ((step s (B p.1) v (U p.1))^[n] (F p.1))) := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_step s v (F := fun a => (step s (B a) v (U a))^[n] (F a))
        (fun a => iterate_step_homogeneous s (B a) v (U a) hd (hh a) n) ih hb hu
  simp only [evolve, map_sum, map_mul, eval_C]
  exact continuous_finsetSum _ fun n _ =>
    (((ht.comp continuous_fst).pow n).div_const (n.factorial : ℝ)).mul (hi n)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
