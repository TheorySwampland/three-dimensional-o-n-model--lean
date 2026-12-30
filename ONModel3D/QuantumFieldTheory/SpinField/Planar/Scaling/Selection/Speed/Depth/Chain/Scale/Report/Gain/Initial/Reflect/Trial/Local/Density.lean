module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Key
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
import Mathlib.MeasureTheory.Integral.Prod

/-! The local step uses the full conditional density averaged over
completions of its key. This defines a normalized positive density even
on keys of probability zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open LayerBridge.Exterior (read continuous_read)
open ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t : ℕ} {P : Sensor A 0 L} {κ : ℝ} {T : Finset Site} {i : Site}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Density of the missing cell, evaluated at a candidate filling. -/
def cellDensity (P : Sensor A 0 L) (T : Finset Site) (i : Site)
    (q : Word A R × Ω) (ξ : Pattern 2 (tile 0 L i)) : ℝ :=
  density P (Carrier.extend q.1) T i (fillRegion (tile 0 L i) q.2 ξ)

/-- Average over the missing part of the observation. -/
def localDensity (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (y : Word A R) (σ : Ω) : ℝ :=
  ∫ q, cellDensity P T i q (read (tile 0 L i) σ) ∂completion μ L t T i (y,σ)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem read_fill (V : Finset Site) (σ : Ω) (ξ : Pattern 2 V) :
    read V (fillRegion V σ ξ) = ξ := by
  funext j
  simp only [LayerBridge.Exterior.read,fillRegion,dite_eq_left j.property]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem fill_read (V : Finset Site) (σ : Ω) : fillRegion V σ (read V σ) = σ := by
  funext j
  simp only [LayerBridge.Exterior.read,fillRegion]
  split <;> rfl

private theorem fill_test {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (V : Finset Site) {f : X → Ω → ℝ} {b : ℝ} (hf : ∀ x, Test (f x) b) :
    Test (fun q : (X × Ω) × Pattern 2 V => f q.1.1 (fillRegion V q.1.2 q.2)) b := by
  have hm : Measurable (fun q : X × Ω => f q.1 q.2) :=
    measurable_from_prod_countable_right fun y => (hf y).1
  have hg : Measurable (fun q : (X × Ω) × Pattern 2 V => fillRegion V q.1.2 q.2) :=
    (continuous_fillRegion V).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  exact ⟨hm.comp (measurable_fst.fst.prodMk hg),fun q => (hf q.1.1).2 _⟩

theorem cellDensity_test {b : ℝ} (hb : ∀ x, Test (density P x T i) b) :
    Test (fun q : (Word A R × Ω) × Pattern 2 (tile 0 L i) => cellDensity P T i q.1 q.2) b :=
  fill_test (tile 0 L i) (f := fun y : Word A R => density P (Carrier.extend y) T i)
    fun y => hb (Carrier.extend y)

private theorem mix_test {X : Type} [MeasurableSpace X] (K : Kernel Ω X) [IsMarkovKernel K]
    {V : Finset Site} {f : X → Pattern 2 V → ℝ} {a b : ℝ}
    (hf : Test (fun p : X × Pattern 2 V => f p.1 p.2) b) (ha : ∀ x z, a ≤ f x z) :
    Test (fun σ => ∫ q, f q (read V σ) ∂K σ) b ∧ ∀ σ, a ≤ ∫ q, f q (read V σ) ∂K σ := by
  have h₁ : Test (fun p : Ω × X => f p.2 (read V p.1)) b :=
    hf.comp (measurable_snd.prodMk ((continuous_read V).measurable.comp measurable_fst))
  have h₂ (σ : Ω) : Test (fun q => f q (read V σ)) b := h₁.comp measurable_prodMk_left
  refine ⟨⟨(h₁.1.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable,
    fun σ => (h₂ σ).mean (K σ)⟩,fun σ => ?_⟩
  exact le_trans (by rw [integral_const,probReal_univ,one_smul])
    (integral_mono (integrable_const a) ((h₂ σ).integrable _) fun q => ha q _)

theorem localDensity_bounds (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (t : ℕ)
    (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (T : Finset Site) (i : Site) :
    ∃ a > (0:ℝ), ∃ b, ∀ y, Test (localDensity P μ t T i y) b ∧ ∀ σ, a ≤ localDensity P μ t T i y σ := by
  obtain ⟨a,ha,b,hb⟩ := density_bounds hκ hP hκ' T i
  have ht := cellDensity_test (R := R) (fun x => (hb x).1)
  refine ⟨a,ha,b,fun y => ?_⟩
  exact mix_test ((completion μ L t T i).comap (Prod.mk y) measurable_prodMk_left)
    (f := cellDensity P T i) (a := a) ht (fun q ξ => (hb (Carrier.extend q.1)).2 _)

theorem localDensity_fill (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (hi : i ∈ T) (y : Word A R) (σ : Ω) (ξ : Pattern 2 (tile 0 L i)) :
    localDensity P μ t T i y (fillRegion (tile 0 L i) σ ξ) =
      ∫ q, cellDensity P T i q ξ ∂completion μ L t T i (y,σ) := by
  have he : key L t T i (y,fillRegion (tile 0 L i) σ ξ) = key L t T i (y,σ) :=
    key_eq (fun _ _ => rfl) fun w hw => dite_eq_right fun h =>
      (mem_sdiff.mp hw).2 ((Block.mem_tile.mp h).symm ▸ hi)
  rw [localDensity,read_fill]
  rw [completion_congr μ he]

theorem localDensity_one (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (t : ℕ)
    (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (hi : i ∈ T) (y : Word A R) (σ : Ω) :
    (∫ ξ, localDensity P μ t T i y (fillRegion (tile 0 L i) σ ξ) ∂reference 2 (tile 0 L i)) = 1 := by
  obtain ⟨_,_,b,hb⟩ := density_bounds hκ hP hκ' T i
  have ht := cellDensity_test (R := R) (fun x => (hb x).1)
  let K := completion μ L t T i (y,σ)
  let V := tile 0 L i
  have : IsProbabilityMeasure (reference 2 V) := by unfold reference; infer_instance
  simp only [localDensity_fill P μ t hi]
  rw [← integral_integral_swap (f := cellDensity P T i) (ht.integrable (K.prod (reference 2 V)))]
  have he (q : Word A R × Ω) : (∫ ξ, cellDensity P T i q ξ ∂reference 2 V) = 1 :=
    density_one P (Carrier.extend q.1) hi q.2
  rw [integral_congr_ae (.of_forall he),integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
