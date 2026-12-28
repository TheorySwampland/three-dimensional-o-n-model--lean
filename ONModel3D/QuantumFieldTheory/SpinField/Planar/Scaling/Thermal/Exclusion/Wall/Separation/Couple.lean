module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Discord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Angular

/-! Sample a new configuration under a positive preparation and an
old one from the vacuum given the retained angles. Test their two
hole records jointly using fixed finite magnetic scores. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
variable {G : ι → Set Site} {μ : ι → Measure Spin} {k : Γ}
  {M : ProbabilityMeasure ((I → ℝ) × (I → ℝ))}

def Couples (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : I → Annulus t) (G : ι → Set Site) (μ : ι → Measure Spin)
    (M : ProbabilityMeasure ((I → ℝ) × (I → ℝ))) : Prop :=
  ∀ F Z : Decision I, Tendsto (fun i =>
    ∫ σ, (F.pull g).lattice h (j i) σ *
      predictOld (G i) ((Z.pull g).lattice h (j i)) σ ∂μ i) l
    (𝓝 (∫ z, F.read z.1 * Z.read z.2 ∂M.toMeasure))

theorem Couples.discord (hc : Couples h l j g G μ M) (F : Decision I) :
    Tendsto (fun i => Patch.discord (μ i) ((F.pull g).lattice h (j i))
      (predictOld (G i) ((F.pull g).lattice h (j i)))) l
      (𝓝 (Patch.discord M.toMeasure (fun z => F.read z.1) (fun z => F.read z.2))) := by
  have hl := hc F (Decision.one I)
  have hr := hc (Decision.one I) F
  have he (n) (σ : Spin) : ((Decision.one I).pull g).lattice h n σ = 1 := rfl
  have hz (A : Set Site) (n) (σ : Spin) :
      predictOld A (((Decision.one I).pull g).lattice h n) σ = 1 := by
    simp [predictOld,he]
  simp only [hz,he,Decision.read_one,one_mul,mul_one] at hl hr
  exact (hl.add hr).sub ((hc F F).const_mul 2)

omit [AddCommGroup Γ] [Countable Γ] in
theorem Couples.access (hc : Couples h l j g G (fun _ => vacuum) M) (hS : IsRawField S)
    (hb : Measurable b) (he : ∀ᵐ z ∂M.toMeasure, b z.1 = b z.2) :
    Access h l j G g b := by
  intro k ε hε
  let E := {x | b x = k}
  have hm : MeasurableSet E := hb (measurableSet_singleton k)
  obtain ⟨F,hF,h₁,h₂⟩ := event_three (record g Q) (M.map Prod.fst).toMeasure
    (M.map Prod.snd).toMeasure hm (half_pos hε)
  rw [map_distance M F measurable_fst hm] at h₁
  rw [map_distance M F measurable_snd hm] at h₂
  have hu : (fun z => E.indicator (1 : (I → ℝ) → ℝ) z.2) =ᵐ[M.toMeasure]
      (fun z => E.indicator 1 z.1) := by
    filter_upwards [he] with z hz
    simp only [E,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,hz]
  have h₃ : (∫ z, |E.indicator 1 z.1 - F.read z.2| ∂M.toMeasure) < ε/2 :=
    lt_of_eq_of_lt (integral_congr_ae (hu.symm.mono fun z hh =>
      congrArg (fun r => |r - F.read z.2|) hh)) h₂
  have hv := discord_event (μ := M.toMeasure) (F.measurable.comp measurable_fst)
    (F.measurable.comp measurable_snd) (fun z => F.bound z.1) (fun z => F.bound z.2)
    (Z := fun z => E.indicator 1 z.1)
    ((measurable_const.indicator hm).comp measurable_fst)
    (fun z => by by_cases hz : z.1 ∈ E <;> simp [hz])
  have ht := (hc.discord F).eventually_lt_const
    (hv.trans_lt ((add_lt_add h₁ h₃).trans_eq (add_halves ε)))
  let X := fun i => (F.pull g).lattice h (j i)
  have hx (i) : Valid (X i) := lattice_valid h hS _ _
  refine ⟨F,fun i => predictOld (G i) (X i),hF.trans (half_lt_self hε),
    fun i => predictOld_valid _ (hx i),fun i => predictOld_on _ _,?_⟩
  exact ht.mono fun i hi => (loss_discord (hx i) (predictOld_valid _ (hx i))).trans_lt hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
