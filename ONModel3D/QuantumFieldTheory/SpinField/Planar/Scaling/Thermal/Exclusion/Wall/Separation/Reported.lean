module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ReportCap

/-! A finite report with approximately independent sides given the
report and the ring supplies the finite density approximation. Only
the inner marginal of each outcome needs a magnetic representative. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}
  {c : ι → ℝ} {U : ι → Reading}

def Reported (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (L B K D : ι → Set Site) (η : ι → Measure Spin) : Prop :=
  ∀ ε > (0:ℝ), ∃ (r : ℕ) (c : Fin r → ι → ℝ) (U : Fin r → ι → Reading),
    (∀ k, (∀ i, Valid (U k i)) ∧ (∀ᶠ i in l, Subdensity (η i) (c k i) (U k i)) ∧
      InnerDensity h l j t L (c k) (U k)) ∧
    ∀ᶠ i in l, ∀ Z : Reading, Valid Z → DependsOn Z (D i) →
      |(∫ σ, Z σ ∂η i) -
        ∑ k, c k i * ∫ σ, report (L i) (B i) (K i) (U k i) Z σ ∂vacuum| < ε

variable [∀ i, IsProbabilityMeasure (η i)]

theorem InnerDensity.one_step (hs : InnerDensity h l j t L c U) (hS : IsRawField S)
    (hu : ∀ i, Valid (U i)) (hv : ∀ᶠ i in l, Subdensity (η i) (c i) (U i))
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (hd : Dominates l B (fun _ => vacuum) η) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ι → Measure Spin, (∀ i, IsFiniteMeasure (W i)) ∧
      StepDensity h l j (complete h l j t hS L) B D (fun i => replaced (B i) (K i)) W ∧
      ∀ᶠ i in l, ∀ Z : Reading, Valid Z →
        |c i * (∫ σ, report (L i) (B i) (K i) (U i) Z σ ∂vacuum) - ∫ σ, Z σ ∂W i| < ε := by
  obtain ⟨A,ha,X,Y,hy,hb,he⟩ := hs.cap hu hv (hr.mono fun _ r => r.outside) hd hε
  let ρ := fun i => replaced (B i) (K i)
  let g := complete h l j t hS L
  have hq : Dominates l L (fun _ => vacuum) ρ := by
    intro δ hδ
    exact ⟨δ,hδ,hr.mono fun _ hi _ hx hs => (redrawn hi.outside.le hx hs).trans_lt⟩
  have hx : Approximable h l j g B ρ X.read :=
    (X.approx hS).approximable hS X.valid X.support (complete_on hS) hq
  have hm := hx.mul (.remote hy hb) hS X.valid hy
  have hg : g.On D := fun k =>
    (((complete_on hS) k).and hr).mono fun _ hi => hi.1.mono hi.2.patch
  have hz (i) := (X.valid i).mul (hy i)
  have hw : 0 < (ENNReal.ofReal A).toReal := by rwa [ENNReal.toReal_ofReal ha.le]
  refine ⟨_,?_,(hm.density hS hz hg (hr.mono fun _ hi => hi.remote)).weight hw,?_⟩
  · intro i
    have : IsFiniteMeasure (loaded (ρ i) (fun σ => X.read i σ * Y i σ)) := loaded_finite (hz i)
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  filter_upwards [he] with i hi Z hZ
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal ha.le,loaded_integral _ (hz i)]
  exact hi _ hZ

theorem Reported.density (ht : Reported h l j t L B K D η) (hS : IsRawField S)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (hd : Dominates l B (fun _ => vacuum) η) :
    StepDensity h l j (complete h l j t hS L) B D (fun i => replaced (B i) (K i)) η := by
  refine StepDensity.limit fun ε hε => ?_
  obtain ⟨r,c,U,hU,he⟩ := ht _ (half_pos hε)
  let δ := ε/2/(r+1)
  have hp : 0 < δ := by unfold δ; positivity
  choose W hf hw ha using fun k =>
    (hU k).2.2.one_step hS (hU k).1 (hU k).2.1 hr hd hp
  have : ∀ k i, IsFiniteMeasure (W k i) := hf
  refine ⟨_,StepDensity.sum hw Finset.univ,?_⟩
  filter_upwards [he,eventually_all.mpr ha] with i hi hi' Z hz hs
  rw [integral_finsetSum_measure (fun k _ => hz.int _)]
  refine (abs_sub_le ..).trans_lt ((add_lt_add (hi Z hz hs) ?_).trans_eq (add_halves ε))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt
    ((Finset.sum_le_sum (fun k _ => (hi' k Z hz).le)).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : ((r:ℝ)+1)*δ = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith only [hp,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
