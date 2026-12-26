module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Branch

/-! Continuity of the two observation maps and of the corresponding
conditional and full densities. All densities use the same reference
measure on the spin and center variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable (G : Graph N V E)

theorem continuous_point : Continuous (point (E := E)) := by
  refine continuous_pi fun i => ?_
  have h : Continuous (fun x : Mesh.State (Index E) => (x (i,0), x (i,1))) :=
    (continuous_apply (i,0)).prodMk (continuous_apply (i,1))
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem continuous_now (m k : ℕ) : Continuous (fun ω : World N V E m => now ω k) :=
  continuous_fst.prodMk ((Mesh.continuous_X _).comp continuous_snd)

theorem continuous_scatter (s : ℝ) : Continuous (G.scatter s) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_const.add (continuous_const.mul
      ((continuous_apply i).comp (G.continuous_drift.comp continuous_fst)))).add
      ((continuous_apply i).comp (continuous_point.comp continuous_snd)))

theorem continuous_path (m : ℕ) (Δ : ℝ) : Continuous (G.path (m := m) Δ) :=
  continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_scatter G (Polar.time Δ j)).snd.comp
      (continuous_now m (j.val+1))))

variable [Fintype E]

theorem continuous_scene_product (s : ℝ) : Continuous fun x : Scene N V E =>
    ∏ i, Normal.pdf s (1 + (s:ℂ) * G.drift x.1 i) (x.2 i) :=
  continuous_finsetProd _ fun i _ => (Normal.continuous_pdf s).comp
    ((continuous_const.add (continuous_const.mul
      ((continuous_apply i).comp (G.continuous_drift.comp continuous_fst)))).prodMk
        ((continuous_apply i).comp continuous_snd))

theorem polar_continuous {X : Type} [TopologicalSpace X] {F : X → ℂ}
    {Z : X → Fin m → ℂ} (Δ : ℝ) (hF : Continuous F) (hZ : Continuous Z) :
    Continuous (fun x => Polar.density Δ (F x) (Z x)) := by
  unfold Polar.density
  refine continuous_finsetProd
    (f := fun j x => Normal.pdf Δ ((Δ:ℂ) * F x) (Polar.increment (Z x) j)) _ ?_
  intro j _
  have h₁ := (continuous_const (y := (Δ:ℂ))).mul hF
  have h₂ := (continuous_apply j).comp' (Polar.continuous_increment.comp' hZ)
  have h := (Normal.continuous_pdf Δ).comp' (h₁.prodMk h₂)
  simpa only [Function.uncurry, Pi.mul_apply] using h

theorem continuous_path_product (m : ℕ) (Δ : ℝ) : Continuous fun z : Path N V E m =>
    ∏ i, Polar.density Δ (G.drift z.1 i) (z.2 i) :=
  continuous_finsetProd
    (f := fun i (z : Path N V E m) => Polar.density Δ (G.drift z.1 i) (z.2 i))
    univ fun i _ => polar_continuous Δ
      ((continuous_apply i).comp' (G.continuous_drift.comp' continuous_fst))
      ((continuous_apply i).comp' continuous_snd)

variable [Fintype V]

theorem continuous_sceneDensity (s : ℝ) : Continuous (G.sceneDensity s) :=
  (G.continuous_density.comp continuous_fst).mul (continuous_scene_product G s)

theorem continuous_pathDensity (m : ℕ) (Δ : ℝ) : Continuous (G.pathDensity (m := m) Δ) :=
  (G.continuous_density.comp continuous_fst).mul (continuous_path_product G m Δ)

theorem sceneDensity_pos (hs : 0 < s) (z : Scene N V E) : 0 < G.sceneDensity s z :=
  mul_pos (G.density_pos _) (prod_pos fun _ _ => Normal.pdf_pos hs _ _)

theorem pathDensity_pos (hΔ : 0 < Δ) (z : Path N V E m) : 0 < G.pathDensity Δ z :=
  mul_pos (G.density_pos _) (prod_pos fun _ _ => Polar.density_pos hΔ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
