module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.FixedExterior

/-! On the charged side it suffices to discard exterior tests
whose weak magnetic projection is zero. The remaining inputs are
the location of that projection and pairings of fixed decisions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}
  {F : Decision I}

def WeakZero (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (W : ι → Reading) : Prop :=
  ∀ G : Field 2 →ᵇ ℝ, Tendsto
    (fun i => ∫ σ, G (Window.normalized h (j i) σ) * W i σ ∂vacuum) l (𝓝 0)

def Discards (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (g : Sheet h l j t I) (D : ι → Set Site) (ρ : ι → Measure Spin) : Prop :=
  ∀ W : ι → Reading, (∀ i, Measurable (W i)) → (∀ i σ, |W i σ| ≤ 1) →
    (∀ᶠ i in l, DependsOn (W i) (D i)) → WeakZero h l j W →
    ∀ F : Decision I, Tendsto (fun i => ∫ σ, g.score F i σ * W i σ ∂ρ i) l (𝓝 0)

def Regional (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (B : ι → Set Site) (V : Set (Point 2)) : Prop :=
  ∀ Y : ι → Reading, (∀ i, Valid (Y i)) → (∀ᶠ i in l, DependsOn (Y i) (B i)) →
    ∀ y, ProjectsField h l j Y y → Seen Q V y

theorem ProjectsField.difference (hx : ProjectsField h l j X y) (hy : ProjectsField h l j Y y)
    (hS : IsRawField S) (ha : ∀ i, Valid (X i)) (hb : ∀ i, Valid (Y i)) :
    WeakZero h l j (fun i σ => X i σ - Y i σ) := by
  intro G
  have he := (hx.2.2 G).sub (hy.2.2 G)
  rw [sub_self] at he
  refine he.congr fun i => ?_
  have hg : Integrable (fun σ => G (Window.normalized h (j i) σ)) vacuum :=
    (G.continuous.comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi (T : Reading) (ht : Valid T) :
      Integrable (fun σ => G (Window.normalized h (j i) σ) * T σ) vacuum :=
    hg.mul_bdd ht.1.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact ht.abs σ)
  simp_rw [mul_sub]
  exact (integral_sub (hi _ (ha i)) (hi _ (hb i))).symm

theorem Carries.sector [∀ i, IsFiniteMeasure (ρ i)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : Measurable x) (hz : Measurable z) (hm : M.toMeasure.map z ≪ Q.toMeasure)
    (hs : ∀ᶠ i in l, B i ⊆ D i ∧ location (Window.mesh h (j i)) ⁻¹' V ⊆ D i)
    (hr : Regional h l j B V)
    (hf : FixedExterior h l j g V ρ M x z) (hd : Discards h l j g D ρ) :
    Carries h l j g B ρ M x z := by
  intro Y hv hb y hy F
  obtain ⟨W,hw,he,ha,ht⟩ := hf.track hν hS hj hx hz hm hy (hr Y hv hb _ hy) F
  have hs' : ∀ᶠ i in l, DependsOn (fun σ => Y i σ - W i σ) (D i) :=
    (hs.and hb).mono fun i hi _ _ h =>
      congrArg₂ (· - ·) ((hi.2.mono hi.1.1) h) (((he i).mono hi.1.2) h)
  have hu := hd (fun i σ => Y i σ - W i σ) (fun i => ((hv i).1.sub (hw i).1))
    (fun i σ => ((hv i).gap (hw i) |>.2 σ).2) hs' (hy.difference ha hS hv hw) F
  have hh := hu.add ht
  rw [zero_add] at hh
  refine hh.congr fun i => ?_
  have hm := g.valid hS F i
  simp_rw [mul_sub]
  rw [integral_sub ((hm.mul (hv i)).int _) ((hm.mul (hw i)).int _),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
