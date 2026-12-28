module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Visible

/-! A weak support property for ordinary angular data on a punctured
wall. If a reading is already strongly magnetic elsewhere on the
annulus, the localized weak approximation is automatically strong.
No source-weighted approximation is used in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology

abbrev Spin := SpinConfiguration 2
abbrev Reading := Spin → ℝ

def Valid (X : Reading) : Prop := Measurable X ∧ ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1

variable {X Y Z : Reading} {μ : Measure Spin} {s : Set Site}

theorem Valid.abs (hx : Valid X) (σ : Spin) : |X σ| ≤ 1 :=
  (abs_of_nonneg (hx.2 σ).1).trans_le (hx.2 σ).2

theorem Valid.int (hx : Valid X) (μ : Measure Spin) [IsFiniteMeasure μ] : Integrable X μ :=
  .of_bound hx.1.aestronglyMeasurable 1 (.of_forall fun σ => by
    rw [Real.norm_eq_abs]
    exact hx.abs σ)

theorem Valid.gap (hx : Valid X) (hy : Valid Y) : Valid (fun σ => |X σ - Y σ|) :=
  ⟨(hx.1.sub hy.1).abs,fun σ => ⟨abs_nonneg _,abs_le.mpr (by
    have h := hx.2 σ
    have h' := hy.2 σ
    constructor <;> linarith only [h.1,h.2,h'.1,h'.2])⟩⟩

def loss (μ : Measure Spin) (X Y : Reading) := ∫ σ, |X σ - Y σ| ∂μ

theorem loss_symm (μ : Measure Spin) (X Y : Reading) : loss μ X Y = loss μ Y X := by
  exact integral_congr_ae (.of_forall fun _ => abs_sub_comm ..)

theorem triangle [IsFiniteMeasure μ] (hx : Valid X) (hy : Valid Y) (hz : Valid Z) :
    loss μ X Z ≤ loss μ X Y + loss μ Y Z := by
  unfold loss
  rw [← integral_add ((hx.gap hy).int μ) ((hy.gap hz).int μ)]
  exact integral_mono ((hx.gap hz).int μ) (((hx.gap hy).int μ).add ((hy.gap hz).int μ))
    fun _ => abs_sub_le ..

theorem gap_on (hx : DependsOn X s) (hy : DependsOn Y s) :
    DependsOn (fun σ => |X σ - Y σ|) s :=
  fun _ _ h => congrArg abs (congrArg₂ (· - ·) (hx h) (hy h))

def against (X Y Z : Reading) := ∫ σ, (X σ - Y σ) * Z σ ∂vacuum

private theorem against_int (hx : Valid X) (hy : Valid Y) (hz : Valid Z) :
    Integrable (fun σ => (X σ - Y σ) * Z σ) vacuum := by
  refine Integrable.of_bound ((hx.1.sub hy.1).mul hz.1).aestronglyMeasurable 1
    (.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hz.abs σ)).trans ((hx.gap hy).2 σ).2

private theorem pointwise (ε u f g : ℝ) (h : |u-g| ≤ 1) :
    ε * |u-g| ≤ ε^2/4 + |u-f| + (u-g)*f - (u-g)*g := by
  have ha : (u-g)*(u-f) ≤ |u-f| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  nlinarith only [ha,sq_nonneg (ε/2 - |u-g|),sq_abs (u-g)]

theorem estimate (hx : Valid X) (hy : Valid Y) (hz : Valid Z) (ε : ℝ) :
    ε * loss vacuum X Z ≤ ε^2/4 + loss vacuum X Y + against X Z Y - against X Z Z := by
  have ha := (hx.gap hy).int vacuum
  have hb := against_int hx hz hy
  have hc := against_int hx hz hz
  have hd : Integrable (fun _ : Spin => ε^2/4) vacuum := integrable_const _
  have h₁ : Integrable (fun σ => ε^2/4 + |X σ - Y σ|) vacuum := hd.add ha
  have h₂ : Integrable (fun σ => ε^2/4 + |X σ - Y σ| + (X σ - Z σ)*Y σ) vacuum :=
    h₁.add hb
  have he := integral_mono (((hx.gap hz).int vacuum).const_mul ε)
    (h₂.sub' hc) (fun σ => pointwise ε _ _ _ ((hx.gap hz).2 σ).2)
  rw [integral_const_mul,integral_sub h₂ hc,
    integral_add h₁ hb,integral_add hd ha,integral_const,probReal_univ,one_smul] at he
  exact he

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {t : ℝ} {a : ι → Reading} {H D R : ι → Set Site}

theorem lattice_valid (h : Realizes ν S p u Q) (hS : IsRawField S)
    (F : Decision (Annulus t)) (n : ℕ) : Valid (F.lattice h n) :=
  ⟨(F.continuous_lattice h hS n).measurable,F.lattice_bound h n⟩

/-- Vacuum approximation by a finite list of magnetic tests supported
in a prescribed lattice region. -/
def Strong (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (D : ι → Set Site) (a : ι → Reading) : Prop :=
  ∀ ε > (0:ℝ), ∃ F : Decision (Annulus t), ∀ᶠ i in l,
    DependsOn (F.lattice h (j i)) (D i) ∧ loss vacuum (a i) (F.lattice h (j i)) < ε

/-- Localization of the vacuum weak projection. The accuracy is
uniform over the limiting correlations, but the lattice threshold
may depend on the magnetic test. -/
def Weak (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (H R : ι → Set Site) : Prop :=
  ∀ a : ι → Reading, (∀ i, Valid (a i)) → (∀ i, DependsOn (a i) (H i)) →
    ∀ ε > (0:ℝ), ∃ G : Decision (Annulus t),
      (∀ᶠ i in l, DependsOn (G.lattice h (j i)) (R i)) ∧
      ∀ F : Decision (Annulus t), ∀ᶠ i in l,
        |against (a i) (G.lattice h (j i)) (F.lattice h (j i))| < ε

variable {h : Realizes ν S p u Q}

theorem Weak.strong {b : ι → Reading} (hw : Weak h l j t H R) (hS : IsRawField S)
    (ha : ∀ i, Valid (a i)) (hb : ∀ i, Valid (b i)) (hd : ∀ i, DependsOn (b i) (H i))
    (hs : Strong h l j t D a) (he : Tendsto (fun i => loss vacuum (a i) (b i)) l (𝓝 0)) :
    Strong h l j t R b := by
  intro ε hε
  let δ := ε^2/8
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨F,hF⟩ := hs _ hp
  obtain ⟨G,hG,hG'⟩ := hw _ hb hd _ hp
  refine ⟨G,?_⟩
  filter_upwards [hF,hG,hG' F,hG' G,he.eventually_lt_const hp] with i h₁ h₂ h₃ h₄ h₅
  refine ⟨h₂,(mul_lt_mul_iff_right₀ hε).mp ?_⟩
  have hh := triangle (μ := vacuum) (hb i) (ha i) (lattice_valid h hS F (j i))
  rw [loss_symm vacuum (b i) (a i)] at hh
  have hc := estimate (hb i) (lattice_valid h hS F (j i)) (lattice_valid h hS G (j i)) ε
  have hk : ε^2 = 8 * δ := by unfold δ; ring
  linarith only [hh,hc,hk,hp,h₁.2,(abs_lt.mp h₃).2,(abs_lt.mp h₄).1,h₅]

/-- Small nonnegative readings of the first law have small mass
under the second law on this patch. -/
def Dominates (l : Filter ι) (D : ι → Set Site)
    (μ ν : ι → Measure Spin) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in l, ∀ X : Reading, Valid X → DependsOn X (D i) →
    (∫ σ, X σ ∂μ i) < δ → (∫ σ, X σ ∂ν i) < ε

theorem Dominates.transfer {μ ν : ι → Measure Spin} (hd : Dominates l D μ ν)
    (ha : ∀ i, Valid (a i)) (hs : ∀ i, DependsOn (a i) (D i))
    (he : Tendsto (fun i => ∫ σ, a i σ ∂μ i) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, a i σ ∂ν i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := hd _ hε
  filter_upwards [h,he.eventually_lt_const hδ] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun σ => ((ha i).2 σ).1)]
  exact hi _ (ha i) (hs i) hi'

theorem Strong.both {μ : ι → Measure Spin} (hz : Strong h l j t D a)
    (hS : IsRawField S) (ha : ∀ i, Valid (a i)) (hs : ∀ i, DependsOn (a i) (D i))
    (hd : Dominates l D (fun _ => vacuum) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Decision (Annulus t), ∀ᶠ i in l,
      loss vacuum (a i) (F.lattice h (j i)) < ε ∧
      loss (μ i) (a i) (F.lattice h (j i)) < ε := by
  obtain ⟨δ,hδ,hD⟩ := hd _ hε
  obtain ⟨F,hF⟩ := hz _ (lt_min hε hδ)
  refine ⟨F,?_⟩
  filter_upwards [hF,hD] with i hi he
  have hv := lattice_valid h hS F (j i)
  exact ⟨hi.2.trans_le (min_le_left ..),he _ ((ha i).gap hv) (gap_on (hs i) hi.1)
    (hi.2.trans_le (min_le_right ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
