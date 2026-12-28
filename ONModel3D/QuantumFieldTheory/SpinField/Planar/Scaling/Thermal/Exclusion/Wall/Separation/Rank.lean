module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weighted

/-! The finite-rank estimate is needed only before changing
the reference law. Each inner factor is strongly magnetic in
the vacuum, each remote factor may be any bounded angular test. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : I → Annulus t} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

def DensityOn (D : Set Site) (ρ η : Measure Spin) (T : Reading) : Prop :=
  Integrable T ρ ∧ ∀ Z : Reading, Valid Z → DependsOn Z D →
    (∫ σ, Z σ ∂η) = ∫ σ, T σ * Z σ ∂ρ

def LowRank (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (L B D : ι → Set Site) (ρ η : ι → Measure Spin) : Prop :=
  ∀ ε > (0:ℝ), ∃ (r : ℕ) (c : ℝ), 0 < c ∧ ∃ X Y : Fin r → ι → Reading,
    (∀ k, (∀ i, Valid (X k i)) ∧ (∀ i, Valid (Y k i)) ∧
      (∀ᶠ i in l, DependsOn (X k i) (L i)) ∧ (∀ᶠ i in l, DependsOn (Y k i) (B i)) ∧
      MagneticFactor h l j g (X k)) ∧
    ∀ᶠ i in l, ∃ T, DensityOn (D i) (ρ i) (η i) T ∧
      loss (ρ i) T (fun σ => c * ∑ k, X k i σ * Y k i σ) < ε

private theorem finite_integral {μ : Measure Spin} [IsFiniteMeasure μ]
    {r : ℕ} {f : Fin r → Reading} (hf : ∀ k, Valid (f k))
    {c : ℝ} (hc : 0 < c) {Z : Reading} (hz : Valid Z) :
    (∫ σ, Z σ ∂(ENNReal.ofReal c • ∑ k, loaded μ (f k))) =
      ∫ σ, (c * ∑ k, f k σ) * Z σ ∂μ := by
  have : ∀ k, IsFiniteMeasure (loaded μ (f k)) := fun k => loaded_finite (hf k)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul,
    integral_finsetSum_measure (fun k _ => hz.int _)]
  simp_rw [loaded_integral μ (hf _),mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => ((hf k).mul hz).int μ)]

theorem LowRank.density [∀ i, IsProbabilityMeasure (ρ i)]
    (hu : LowRank h l j g L B D ρ η) (hS : IsRawField S) (hs : Supported h l j L g)
    (hl : ∀ᶠ i in l, L i ⊆ D i) (hb : ∀ᶠ i in l, B i ⊆ D i)
    (hd : Dominates l L (fun _ => vacuum) ρ) :
    StepDensity h l j g B D ρ η := by
  have hg : Supported h l j D g :=
    fun k => ((hs k).and hl).mono fun _ hi => hi.1.mono hi.2
  refine StepDensity.limit fun ε hε => ?_
  obtain ⟨r,c,hc,X,Y,hxy,he⟩ := hu _ hε
  let f := fun k i σ => X k i σ * Y k i σ
  have hf (k i) : Valid (f k i) := ((hxy k).1 i).mul ((hxy k).2.1 i)
  have hv (k) : Approximable h l j g B ρ (f k) := by
    obtain ⟨hx,hy,hx',hy',hm⟩ := hxy k
    exact (hm.approximable hS hx hx' hs hd).mul (.remote hy hy') hS hx hy
  let V := fun k i => loaded (ρ i) (f k i)
  have : ∀ k i, IsFiniteMeasure (V k i) := fun k i => loaded_finite (hf k i)
  have ht (k) : StepDensity h l j g B D ρ (V k) := (hv k).density hS (hf k) hg hb
  have hw : 0 < (ENNReal.ofReal c).toReal := by rwa [ENNReal.toReal_ofReal hc.le]
  refine ⟨_,(StepDensity.sum ht Finset.univ).weight hw,?_⟩
  filter_upwards [he] with i hi Z hz hz'
  obtain ⟨T,hT,hq⟩ := hi
  have hi' : Integrable (fun σ => c * ∑ k, f k i σ) (ρ i) :=
    (integrable_finsetSum _ fun k _ => (hf k i).int _).const_mul c
  rw [hT.2 Z hz hz',finite_integral (fun k => hf k i) hc hz]
  exact (test_loss hT.1 hi' hz).trans_lt hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
