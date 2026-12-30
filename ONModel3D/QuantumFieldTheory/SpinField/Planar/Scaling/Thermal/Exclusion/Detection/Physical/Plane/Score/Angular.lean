module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Single

/-! Separate the original experiment from vacuum using only a
finite angular report and magnetic scores on the face.
Only the vacuum needs a finite density approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

def Separated (l : Filter ι) (D : ι → Set Site) (η : ι → Measure (SpinConfiguration 2)) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, ∃ X : Reading, Valid X ∧ DependsOn X (D i) ∧
    (∫ σ, X σ ∂vacuum) < ε ∧ (∫ σ, 1 - X σ ∂η i) < ε

theorem angular {Γ : Type*} [AddCommGroup Γ] {P : ι → Γ → Pair} {A : ι → Finset Site}
    {χ : Γ} (hP : Contest l P χ A) (hχ : χ ≠ 0)
    (hd : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ D i) :
    Separated l D (fun i => (fieldMeasure (P i χ)).toMeasure) := by
  have hx := hP.support (0:Γ)
  have hy := hP.support χ
  have h₁ := hx.mono fun _ hi => hi.1
  have h₂ := hy.mono fun _ hi => hi.1
  have he := support_duel h₁ h₂ hd
  have hp := win hx h₂ (hP.zero χ hχ).1
  have hq := win hy h₁ (hP.zero χ hχ).2
  have hu (i) := Chamber.origin (hP.unit i).1 (hP.unit i).2
  simp only [hu] at hp
  intro ε hε
  filter_upwards [he,hp.eventually_lt_const hε,hq.eventually_lt_const hε] with i hi h₀ hχ'
  let E := Chamber.duel (A i) (P i 0) (P i χ)
  have hv : Valid (1 : Reading) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨E.indicator 1,hv.mask hi.1,hi.indicator (fun _ _ _ => rfl),
    (integral_indicator_one hi.1).trans_lt h₀,?_⟩
  have hh : (fun σ => 1 - E.indicator (1 : Reading) σ) = Eᶜ.indicator (1 : Reading) := by
    funext σ
    by_cases hσ : σ ∈ E <;> simp [hσ]
  rw [hh,integral_indicator_one hi.1.compl]
  refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) hχ'
  intro σ hs
  change ¬ Wall.predict (A i) (P i 0).X σ ≤ Wall.predict (A i) (P i χ).X σ at hs
  exact (lt_of_not_ge hs).le

theorem Separated.switched (hs : Separated l D η)
    (hd : Dominates l D ρ η) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, IsFiniteMeasure (η i)] (hm : StepDensity h l j g B D ρ (fun _ => vacuum))
    (hε : 0 < ε) :
    ∃ Z : ι → Reading, Piecewise h l j g B Z ∧
      ∀ᶠ i in l, (∫ σ, Z i σ ∂vacuum) < ε ∧ (∫ σ, 1 - Z i σ ∂η i) < ε := by
  obtain ⟨d,hd',ht⟩ := hd _ (half_pos hε)
  let c := ε/2
  let e := min c (c*d/4)
  have hc : 0 < c := half_pos hε
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC,m,hp,hq⟩ := hm e he
  let f := fun i σ => shortfall (C/c) (m i σ)
  refine ⟨f,hp.short (div_pos hC hc),?_⟩
  filter_upwards [ht,hq,hs e he] with i ht' h₁ hx
  obtain ⟨X,hX,hX',h₂,h₃⟩ := hx
  have hf : Valid (f i) := h₁.1.shortfall (div_pos hC hc).le
  have hv : DependsOn (f i) (D i) := shortfall_on h₁.2.1
  have h₄ := min_le_left c (c*d/4)
  constructor
  · have hb := (abs_lt.mp (h₁.2.2 _ hf hv)).2
    have hu : C * (∫ σ, m i σ * f i σ ∂ρ i) ≤ c := integral_shortfall h₁.1 hc hC
    unfold e at hb
    unfold c at *
    linarith only [hb,hu,h₄]
  have hr : (∫ σ, X σ * (1 - f i σ) ∂ρ i) < d := by
    have hb := (abs_lt.mp (h₁.2.2 _ hX hX')).1
    have hu : ∀ σ, c * (X σ * (1 - f i σ)) ≤ C * (m i σ * X σ) := by
      intro σ
      have hu : 1 - f i σ ≤ C/c * m i σ := sub_le_comm.mp (le_max_right ..)
      have hu' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (hX.2 σ).1) hc.le
      refine hu'.trans_eq ?_
      field_simp
    have ha := integral_mono ((hX.mul hf.complement).int (ρ i) |>.const_mul c)
      (((h₁.1.mul hX).int (ρ i)).const_mul C) hu
    rw [integral_const_mul,integral_const_mul] at ha
    apply (mul_lt_mul_iff_right₀ hc).mp
    have hh := min_le_right c (c*d/4)
    unfold e at hb h₂
    linarith only [hb,h₂,hh,ha,mul_pos hc hd']
  have h₅ := ht' _ (hX.mul hf.complement) (fun _ _ hg => congrArg₂ (· * ·)
    (hX' hg) (congrArg (1 - ·) (hv hg))) hr
  have hu := integral_mono (hf.complement.int (η i))
    ((hX.complement.int (η i)).add ((hX.mul hf.complement).int (η i))) fun σ => by
      dsimp only [Pi.add_apply]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hX.2 σ).2) (hf.2 σ).1]
  rw [integral_add' (hX.complement.int _) ((hX.mul hf.complement).int _)] at hu
  unfold e c at h₃
  unfold c at h₄
  linarith only [hu,h₅,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
