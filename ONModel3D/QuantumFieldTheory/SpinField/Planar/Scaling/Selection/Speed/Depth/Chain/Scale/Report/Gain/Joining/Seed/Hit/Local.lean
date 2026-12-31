module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Update

/-! Extend a test of the current cell to the complete spin configuration.
Frozen data on both sides give exactly the same extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N t : ℕ} {i : Site} {T : Finset Site} {P : Sensor A 0 L}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}

open Shield.Raw (Reading)
open Shield.Frontier (Reads Bounded)

variable {Y : Type} [MeasurableSpace Y] {g : Word A N × Ω → Y} {d : Y → Y} {V : Reading Y}

def patch (L : ℕ) (i : Site) (q : Word A N × Ω) (σ : Ω) :=
  (q.1,overwrite 0 L {i} σ q.2)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_patch (L : ℕ) (i : Site) (q : Word A N × Ω) : Measurable (patch L i q) := by
  refine measurable_const.prodMk (Measurable.of_eval fun j => ?_)
  by_cases hj : index 0 L j ∈ ({i} : Finset Site)
  · simpa only [overwrite,ite_eq_left hj] using!
      measurable_pi_apply (X := fun _ : Site => Spin 2) j
  simp only [overwrite,ite_eq_right hj]
  exact measurable_const

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem local_patch (L : ℕ) (i : Site) (q : Word A N × Ω) (F : Word A N × Ω → ℝ) :
    DependsOn (F ∘ patch L i q) (tile 0 L i : Set Site) := by
  intro σ τ he
  refine congrArg F (Prod.ext rfl (funext fun j => ?_))
  by_cases hj : index 0 L j ∈ ({i} : Finset Site)
  · simp only [patch,overwrite,ite_eq_left hj,he j (Block.mem_tile.mpr (Finset.mem_singleton.mp hj))]
  simp only [patch,overwrite,ite_eq_right hj]

def Sees (L : ℕ) (i : Site) (g : Word A N × Ω → Y) (d : Y → Y) (V : Reading Y) :=
  ∀ q q' : Word A N × Ω, d (g q) = d (g q') →
    (∀ j ∈ tile 0 L i, q.2 j = q'.2 j) → V.view (g q) = V.view (g q')

theorem patch_mean (hi : i ∈ T) (hg : Measurable g)
    (hd : Keeps L T (d ∘ g)) (hv : Sees L i g d V)
    {q q' : Word A N × Ω} (hq : d (g q) = d (g q'))
    {f : Y → ℝ} (hf : Bounded f) (hr : Reads V.view f) :
    (∫ z, f (g z) ∂redraw P N T q') =
      ∫ σ, f (g (patch L i q σ)) ∂(resample P q'.1 T q'.2).toMeasure := by
  rw [mean q' (show Measurable (fun z => f (g z)) from hf.measurable.comp hg)]
  refine integral_congr_ae (resample_fixed.mono fun σ hσ => ?_)
  refine hr _ _ (hv (q'.1,σ) (patch L i q σ) ?_ ?_)
  · have h₁ : d (g (q'.1,σ)) = d (g q') := hd q' σ hσ
    have h₂ : d (g (patch L i q σ)) = d (g q) := by
      refine hd q _ fun j hj => ite_eq_right ?_
      exact fun h => hj ((Finset.mem_singleton.mp h).symm ▸ hi)
    rw [h₁,h₂,hq]
  intro j hj
  exact (ite_eq_left (Finset.mem_singleton.mpr (Block.mem_tile.mp hj))).symm

variable [Nonempty A] {Z : Word A N × Ω → ℝ}

theorem cost (hi : i ∈ T) (hg : Measurable g)
    (hd : Keeps L T (d ∘ g)) (hv : Sees L i g d V)
    (hk : ∀ q q', d (g q) = d (g q') → key L t T i q = key L t T i q')
    (hc : ∀ q q' : Word A N × Ω, key L t T i q = key L t T i q' →
      ∀ f : Ω → ℝ, Check f 1 → DependsOn f (tile 0 L i : Set Site) →
        |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
          ∫ ξ, f ξ ∂(resample P q'.1 T q'.2).toMeasure| ≤ Z q + Z q') :
    Cost g d V (redraw P N T) Z := by
  intro q q' hq f hf hr
  rw [patch_mean hi hg hd hv (q := q) rfl hf hr,patch_mean hi hg hd hv hq hf hr]
  have ht : Check f 1 := ⟨hf.measurable,fun z => by
    rw [abs_of_nonneg (hf.lower z)]; exact hf.upper z⟩
  exact (le_abs_self _).trans (hc q q' (hk q q' hq) _
    ((ht.comp hg).comp (measurable_patch L i q)) (local_patch L i q (f ∘ g)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
