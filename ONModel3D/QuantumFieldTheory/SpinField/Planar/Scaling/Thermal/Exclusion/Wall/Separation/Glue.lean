module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Order

/-! Glue two one-sided comparisons. In the overlap only the
opposite direction of comparison is used. The proof is uniform in
the angular score and permits zero densities. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory

def Side (A B E : Set Site) (μ : Measure Spin) : Prop :=
  ∃ (J : Set Site) (Y : Reading), J ⊆ A ∩ B ∧ Valid Y ∧ DependsOn Y B ∧
    ∀ X : Reading, Valid X → DependsOn X E →
      (∫ σ, X σ ∂μ) = ∫ σ, tilt A J Y X σ ∂μ

variable {A B E J K : Set Site} {X Y Z : Reading} {μ ν : Measure Spin}

theorem Side.plain (hj : J ⊆ A ∩ B)
    (h : ∀ X : Reading, Valid X → DependsOn X E →
      (∫ σ, X σ ∂μ) = ∫ σ, average A J X σ ∂μ) : Side A B E μ := by
  refine ⟨J,1,hj,⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩,fun _ _ _ => rfl,
    fun X hx he => ?_⟩
  rw [tilt_plain,h X hx he]

private theorem tilt_restrict (hd : DependsOn X E) (hh : A ∩ B ⊆ E)
    (hy : DependsOn Y B) (hj : J ⊆ A ∩ B) :
    DependsOn (tilt A J Y X) (E ∩ A) :=
  (tilt_scope hy hd Set.Subset.rfl hj).mono
    (Set.union_subset Set.Subset.rfl (Set.subset_inter hh Set.inter_subset_left))

private theorem glued (ha : Side A B E μ) (hb : Side B A E ν)
    (hh : A ∩ B ⊆ E) (he : E ⊆ A ∪ B) (hx : Valid X) (hd : DependsOn X E) :
    ∃ F G T : Reading, Valid F ∧ Valid G ∧ Valid T ∧
      DependsOn F (E ∩ A) ∧ DependsOn G (E ∩ B) ∧ DependsOn T (A ∩ B) ∧
      (∫ σ, X σ ∂μ) = (∫ σ, F σ ∂μ) ∧ (∫ σ, F σ ∂ν) = (∫ σ, T σ ∂ν) ∧
      (∫ σ, T σ ∂μ) = (∫ σ, G σ ∂μ) ∧ (∫ σ, G σ ∂ν) = ∫ σ, X σ ∂ν := by
  obtain ⟨J,Y,hj,hy,hu,h₁⟩ := ha
  obtain ⟨K,Z,hk,hz,hv,h₂⟩ := hb
  let F := tilt A J Y X
  let G := tilt B K Z X
  let T := tilt A J Y G
  have hf : Valid F := tilt_valid _ _ hy hx
  have hg : Valid G := tilt_valid _ _ hz hx
  have hF := tilt_restrict hd hh hu hj
  have hG := tilt_restrict hd ((Set.inter_comm B A).le.trans hh) hv hk
  have hT : DependsOn T (A ∩ B) := (tilt_scope hu hG Set.Subset.rfl hj).mono
    (Set.union_subset (fun x (h : x ∈ (E ∩ B) ∩ A) => ⟨h.2,h.1.2⟩) Set.Subset.rfl)
  refine ⟨F,G,T,hf,hg,tilt_valid _ _ hy hg,hF,hG,hT,h₁ X hx hd,?_,
    (h₁ G hg (hG.mono Set.inter_subset_left)).symm,(h₂ X hx hd).symm⟩
  refine (h₂ F hf (hF.mono Set.inter_subset_left)).trans ?_
  exact integral_congr_ae (.of_forall fun σ => (tilt_commute hx hy hz hd he hu hv
    (hj.trans Set.inter_subset_right) (hk.trans Set.inter_subset_right) σ).symm)

variable {ι : Type*} {l : Filter ι} {a b e : ι → Set Site} {u v : ι → Measure Spin}

theorem Dominates.glue
    (ha : Dominates l (fun i => e i ∩ a i) u v)
    (hb : Dominates l (fun i => e i ∩ b i) u v)
    (hd : Dominates l (fun i => a i ∩ b i) v u)
    (hs : ∀ᶠ i in l, a i ∩ b i ⊆ e i ∧ e i ⊆ a i ∪ b i ∧
      Side (a i) (b i) (e i) (u i) ∧ Side (b i) (a i) (e i) (v i)) :
    Dominates l e u v := by
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := hb _ hε
  obtain ⟨η,hη,h₂⟩ := hd _ hδ
  obtain ⟨ζ,hζ,h₃⟩ := ha _ hη
  refine ⟨ζ,hζ,?_⟩
  filter_upwards [hs,h₁,h₂,h₃] with i hi hu hv hw X hx hX ht
  obtain ⟨F,G,T,hf,hg,hq,hF,hG,hT,h₄,h₅,h₆,h₇⟩ :=
    glued hi.2.2.1 hi.2.2.2 hi.1 hi.2.1 hx hX
  exact h₇.symm.trans_lt (hu G hg hG (h₆.symm.trans_lt
    (hv T hq hT (h₅.symm.trans_lt (hw F hf hF (h₄.symm.trans_lt ht))))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
