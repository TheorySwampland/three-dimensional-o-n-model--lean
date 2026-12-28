module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Repair

/-! The projection hypothesis on fixed smooth probes controls the
prediction of every bounded magnetic face reading. In the complete
face record its conditional prediction is itself a coordinate. -/

public section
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
  {R : ι → Set Site}

open StatisticalMechanics.CenterPlane

theorem predict_contraction (J : Set Site) {X Y : Reading} (hx : Valid X) (hy : Valid Y) :
    loss vacuum (predictOld J X) (predictOld J Y) ≤ loss vacuum X Y := by
  have hv := hx.gap hy
  have he := (integral_congr_ae (predictOld_eq J hv).symm).trans
    (integral_condExp (observed_le _ _))
  refine le_trans ?_ he.le
  refine integral_mono (((predictOld_valid J hx).gap (predictOld_valid J hy)).int vacuum)
    ((predictOld_valid J hv).int vacuum) fun σ => ?_
  have ht := abs_integral_le_integral_abs (μ := redraw J σ) (f := fun τ => X τ - Y τ)
  rw [integral_sub (hx.int _) (hy.int _)] at ht
  exact ht

theorem Recovers.strong (hr : Recovers h l j t J R) (hS : IsRawField S)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t (fun _ => Set.univ) X) :
    Strong h l j t (fun _ => Set.univ) (fun i => predictOld (J i) (X i)) := by
  intro ε hε
  obtain ⟨F,hf⟩ := hs _ (half_pos hε)
  obtain ⟨G,hg⟩ := hr F _ (half_pos hε)
  refine ⟨G,?_⟩
  filter_upwards [hf,hg] with i hi hi'
  refine ⟨hi'.1.mono (Set.subset_univ _),?_⟩
  have ht := (predict_contraction (J i) (hx i) (lattice_valid h hS F (j i))).trans_lt hi.2
  exact (triangle (predictOld_valid (J i) (hx i))
    (predictOld_valid (J i) (lattice_valid h hS F (j i)))
    (lattice_valid h hS G (j i))).trans_lt ((add_lt_add ht hi'.2).trans_eq (add_halves ε))

theorem Sheet.strong (g : Sheet h l j t I) (F : Decision I) :
    Strong h l j t (fun _ => Set.univ) (g.score F) := by
  intro ε hε
  obtain ⟨G,hg⟩ := g.magnetic F _ hε
  exact ⟨G,hg.mono fun i hi => ⟨fun _ _ he => congrArg (G.lattice h (j i))
    (funext fun x => he x trivial),hi⟩⟩

theorem Recovers.predicts (hr : Recovers h l j t J R) (hS : IsRawField S)
    (hl : ∀ᶠ i in l, J i ⊆ L i) :
    (complete h l j t hS L).Predicts J := by
  let g := complete h l j t hS L
  intro F
  let X : Channel h l j t L :=
    ⟨fun i => predictOld (J i) (g.score F i),fun i => predictOld_valid _ (g.valid hS F i),
      hl.mono fun i hi => (predictOld_on _ _).mono hi,
      hr.strong hS (g.valid hS F) (g.strong F)⟩
  exact X.approx hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
