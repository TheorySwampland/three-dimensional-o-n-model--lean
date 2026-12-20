module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Contrast

/-! The squared transfer kernel uses a repeated left endpoint. Only the
numerator is symmetric. Translation invariance makes the two successive
links contribute the same amount, os/vector/surface.md, lines 12–40. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain Prism Separation PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {β : ℝ} {r : ℕ} {t : ℤ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

def link (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) :
    C(Pattern N B × Pattern N B,ℝ) :=
  ⟨fun z => Real.log (power (spin N B hβ) r z.1 z.2),
    (continuous_power (spin N B hβ) r).log (fun _ => (power_pos _ _ _ _).ne')⟩

def reading (k : Fin 3) (B : Finset Site) (t u : ℤ)
    (F : C(Pattern N B × Pattern N B,ℝ)) (z : SpinConfiguration N × SpinConfiguration N) : ℝ :=
  F (rowAt k B t z.2,rowAt k B u z.1)

theorem continuous_reading (k : Fin 3) (B : Finset Site) (t u : ℤ)
    (F : C(Pattern N B × Pattern N B,ℝ)) : Continuous (reading k B t u F) :=
  F.continuous.comp (((continuous_rowAt _ _ _).comp continuous_snd).prodMk
    ((continuous_rowAt _ _ _).comp continuous_fst))

theorem contrast_second (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (hβ : 0 ≤ β) (r : ℕ) :
    contrast μ (reading k B ((2*r:ℕ)+2) (1+r) (link N B hβ r)) =
      contrast μ (reading k B 0 (1+r) (link N B hβ r)) := by
  let F := link N B hβ r
  have hs (x y) : F (x,y) = F (y,x) := congrArg Real.log (power_symm _ _ _ _)
  unfold reading
  rw [contrast_rows ht,contrast_rows ht]
  have he := integral_pair_shift ht k B 0 (1+r) (1+r) F
  rw [zero_add,show (1:ℤ)+r+(1+r) = (↑(2*r:ℕ) : ℤ)+2 by omega] at he
  refine congrArg (· - _) (Eq.trans ?_ he)
  exact integral_congr_ae (Eventually.of_forall fun σ => hs _ _)

private theorem continuous_end (k : Fin 3) (B : Finset Site) (t u : ℤ)
    (F : C(Pattern N B × Pattern N B,ℝ)) :
    Continuous (fun σ => F (rowAt k B t σ,rowAt k B u σ)) :=
  F.continuous.comp ((continuous_rowAt _ _ _).prodMk (continuous_rowAt _ _ _))

theorem charge_eq_link (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (hβ : 0 ≤ β) (r : ℕ) :
    charge k B hβ r 0 μ μ =
      2 * contrast μ (reading k B 0 (1+r) (link N B hβ r)) := by
  let f := reading k B 0 (1+r) (link N B hβ r)
  let g := reading k B ((2*r:ℕ)+2) (1+r) (link N B hβ r)
  let d (σ : SpinConfiguration N) := link N B hβ (2*r+1)
    (rowAt k B 0 σ,rowAt k B ((2*r:ℕ)+2) σ)
  have hf : Continuous f := continuous_reading _ _ _ _ _
  have hg : Continuous g := continuous_reading _ _ _ _ _
  have hd : Continuous d := continuous_end _ _ _ _ _
  have he : Function.uncurry (middleLog (N := N) k B hβ r 0) =
      fun z => (f z + g z) - d z.2 := by
    funext z
    rw [Function.uncurry_apply_pair,middleLog,bridge_apply,
      Real.log_div (mul_pos (power_pos _ _ _ _) (power_pos _ _ _ _)).ne'
        (power_pos _ _ _ _).ne',Real.log_mul (power_pos _ _ _ _).ne' (power_pos _ _ _ _).ne',
      zero_add,zero_add]
    rfl
  rw [charge_self,he,contrast_snd μ (F := fun z => f z + g z) (hf.add hg) hd,
    contrast_add μ hf hg,show contrast μ g = contrast μ f from contrast_second ht k B hβ r,two_mul]

theorem contrast_middle (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ) :
    let K : C(D.Row × D.Row,ℝ) := ⟨fun p => Real.log (middleDensity D hβ r p.1 p.2),
      by
        simp_rw [middle_eq_bridge]
        exact ((bridge (spin N D.B hβ) r).continuous.log (fun _ => (bridge_pos _ _ _).ne')).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))⟩
    contrast D.μ (reading D.k D.B 0 (1+r) K) = charge D.k D.B hβ r 0 D.μ D.μ := by
  intro K
  let f := reading D.k D.B 0 (1+r) (link N D.B hβ r)
  let d (σ : SpinConfiguration N) := link N D.B hβ (2*r+1)
    (rowAt D.k D.B 0 σ,rowAt D.k D.B 0 σ)
  have hf : Continuous f := continuous_reading _ _ _ _ _
  have hd : Continuous d := continuous_end _ _ _ _ _
  have he : reading D.k D.B 0 (1+r) K = fun z => (f z + f z) - d z.2 := by
    funext z
    simp only [reading,K,ContinuousMap.coe_mk,middle_eq_bridge,bridge_apply,
      Real.log_div (mul_pos (power_pos _ _ _ _) (power_pos _ _ _ _)).ne'
        (power_pos _ _ _ _).ne',Real.log_mul (power_pos _ _ _ _).ne' (power_pos _ _ _ _).ne']
    rfl
  rw [he,contrast_snd _ (F := fun z => f z + f z) (hf.add hf) hd,contrast_add _ hf hf,
    charge_eq_link D.stationary,two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
