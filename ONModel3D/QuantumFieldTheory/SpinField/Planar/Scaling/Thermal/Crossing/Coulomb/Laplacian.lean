module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Gram
public import UniqueCFT.Analysis.Newton
public import UniqueCFT.Field.CoulombContinuation
import UniqueCFT.Analysis.SecondDifference
import UniqueCFT.Field.CoulombStencil

/-! The reflected two-point function is smooth near the diagonal
on the open negative half-space. Its harmonicity controls both
variables of the signed Laplacian stencil. Analytic continuation
then removes the ordering in time of the four insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Critical.Rotation (Positive)
open UniqueCFT
open scoped Topology ContDiff

def Newton (K : Kernel 2) (A : ℝ) : Prop :=
  ∀ u v : Point 2, u ≠ v → pair K u v = A / radius (u - v)

private def reflected (A : ℝ) (x y : Point 2) := A / radius (x - mirror y)

variable {K : Kernel 2} {A : ℝ} {x : Point 2}

private theorem reflected_ne {y : Point 2} (hx : x 0 < 0) (hy : y 0 < 0) : x ≠ mirror y := by
  intro h
  have he := congrFun h 0
  rw [mirror_time] at he
  linarith only [hx,hy,he]

private theorem reflected_smooth (A : ℝ) (hx : x 0 < 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (reflected A)) (x,x) := by
  let d : Point 2 × Point 2 → Point 2 := fun z => z.1 - mirror z.2
  have hc : ContDiff ℝ ∞ d := contDiff_fst.sub (mirror.contDiff.comp contDiff_snd)
  have hn : d (x,x) ≠ 0 := sub_ne_zero.mpr (reflected_ne hx hx)
  simpa only [Function.comp_def,sub_zero] using!
    (contDiffAt_newton A hn).comp (x,x) hc.contDiffAt

private theorem reflected_zero (A : ℝ) (hx : x 0 < 0) :
    Tendsto (fun t => diffLaplacian t (fun u => diffLaplacian t (reflected A u) x) x)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_diffLaplacian_kernel (H := reflected A) (reflected_smooth A hx) ?_
  filter_upwards [(continuous_apply (0:Fin 3)).continuousAt.eventually (gt_mem_nhds hx)] with v hv
  exact laplacian3_newton A (reflected_ne hx hv)

private theorem local_four (hc : Chart K) (h₂ : Newton K A)
    (ha : FirstZero.Ball.Analytic K) {z : Config 2 4} (hi : Function.Injective z)
    (hx : z 0 0 < 0) (hy : Positive 0 (z ∘ Fin.succ : Config 2 3)) :
    laplacian3 (fun u => four K ![u,z 1,z 2,z 3]) (z 0) = 0 := by
  obtain ⟨C,hC⟩ := hc.cauchy hy
  have hh : AnalyticAt ℝ (four K) z := ha 4 _ z hi
  have ht := tendsto_diffLaplacian (analyticAt_insert_first hh).contDiffAt
  have hu : {u : Point 2 | u 0 < 0} ∈ 𝓝 (z 0) :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)
  let G (u) := four K ![u,z 1,z 2,z 3]
  have hs := eventually_diffLaplacian_sq_le (g := G) (H := reflected A) (C := C) hu (by
    intro n u w hp
    have he (i j) : pair K (u i) (mirror (u j)) = reflected A (u i) (u j) :=
      h₂ _ _ (reflected_ne (hp i) (hp j))
    have hb := hC n u w hp
    simp_rw [he] at hb
    exact hb)
  have he := le_of_tendsto_of_tendsto (ht.pow 2) ((reflected_zero A hx).mul_const C)
    (hs.filter_mono nhdsWithin_le_nhds)
  rw [zero_mul] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem harmonic_four (hc : Chart K) (h₂ : Newton K A)
    (ha : FirstZero.Ball.Analytic K) {x : Config 2 4} (hx : Function.Injective x) :
    laplacian3 (fun u => four K ![u,x 1,x 2,x 3]) (x 0) = 0 := by
  let z : Config 2 4 := fun i => ![2 * (i.val : ℝ) - 1, 0, 0]
  have hi : Function.Injective (fun i => z i 0) := by
    intro i j hij
    change 2 * (i.val : ℝ) - 1 = 2 * (j.val : ℝ) - 1 at hij
    apply Fin.val_injective
    exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith only [hij])
  have hz : Function.Injective z := fun _ _ h => hi (congrFun h 0)
  refine laplacian3_first_of_germ (F := four K) (fun x hx => ha _ _ x hx) hz ?_ hx
  have hu (i : Fin 4) : ContinuousAt (fun y : Config 2 4 => y i 0) z :=
    ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt
  have hd : ∀ᶠ y : Config 2 4 in 𝓝 z, Function.Injective (fun i => y i 0) := by
    have ht : ∀ᶠ y : Config 2 4 in 𝓝 z, ∀ i j, i ≠ j → y i 0 ≠ y j 0 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases he : i = j
      · exact Eventually.of_forall fun _ h => (h he).elim
      exact (((hu i).ne_iff_eventually_ne (hu j)).mp (hi.ne he)).mono fun _ h _ => h
    exact ht.mono fun _ h i j he => Classical.byContradiction fun hn => h i j hn he
  have hn : z 0 0 < 0 := by norm_num [z]
  have hp (i : Fin 3) : 0 < z i.succ 0 := by fin_cases i <;> norm_num [z]
  filter_upwards [hd,(hu 0).eventually (gt_mem_nhds hn),
    eventually_all.mpr fun i => (hu i.succ).eventually (lt_mem_nhds (hp i))] with y h h₁ h₂'
  exact local_four hc h₂ ha (fun _ _ he => h (congrFun he 0)) h₁
    ⟨h₂',h.comp (Fin.succ_injective 3)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
end
