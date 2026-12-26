module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Label

/-! Numbering an ordinary or mixed list of labels. The real mean of a word agrees with
the ordered-site convention of `Selector.Circle.word`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {κ L : ℝ} {V W : List (Label N)} {n : ℕ} {f : Fin n → Fin N → ℝ}
  {x : Fin n → Site} {s D : Finset (Fin n)}

/-- A table from a numbered subset. -/
def labels (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (s D : Finset (Fin n)) : List (Label N) :=
  s.toList.map fun k => ⟨decide (k ∈ D),f k,x k⟩

theorem product_labels (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (hD : D ⊆ s) (σ : SpinConfiguration N) :
    ∏ k ∈ s, (Label.mk (decide (k ∈ D)) (f k) (x k)).value i j ν R σ =
      ((∏ k ∈ s, look (Circle.null i (f k)) (x k) σ) * ∏ k ∈ D, look (Circle.null i (f k)) (x k) σ) /
        (((√(axial i j ν R) / √2) ^ (s \ D).card * double i j ν R ^ D.card : ℝ) : ℂ) := by
  let z := fun k => look (Circle.null i (f k)) (x k) σ
  have h1 (k) (hk : k ∈ s \ D) :
      (Label.mk (decide (k ∈ D)) (f k) (x k)).value i j ν R σ =
        z k / ((√(axial i j ν R) / √2 : ℝ) : ℂ) := by
    simp [Label.value,z,(Finset.mem_sdiff.mp hk).2]
  have h2 (k) (hk : k ∈ D) :
      (Label.mk (decide (k ∈ D)) (f k) (x k)).value i j ν R σ =
        (z k * z k) / (double i j ν R : ℂ) := by simp [Label.value,z,hk,sq]
  rw [← Finset.prod_sdiff hD,Finset.prod_congr rfl h1,Finset.prod_congr rfl h2,
    Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_const,
    Finset.prod_mul_distrib,div_mul_div_comm,← mul_assoc,Finset.prod_sdiff hD]
  push_cast
  rfl

theorem mean_labels (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (hD : D ⊆ s) :
    mean i j ν R (labels f x s D) = Circle.word i j ν R f x s D := by
  have h1 (σ : SpinConfiguration N) : value i j ν R (labels f x s D) σ =
      ((∏ k ∈ s, look (Circle.null i (f k)) (x k) σ) * ∏ k ∈ D, look (Circle.null i (f k)) (x k) σ) /
        (((√(axial i j ν R) / √2) ^ (s \ D).card * double i j ν R ^ D.card : ℝ) : ℂ) := by
    rw [value,labels,List.map_map,Finset.prod_map_toList]
    exact product_labels i j ν R f x hD σ
  simp only [mean,h1,integral_div,Complex.div_ofReal_re,Circle.word,Circle.read]

theorem mean_word (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (W : List (Label N)) :
    mean i j ν R W = Circle.word i j ν R (fun k => (W.get k).dir)
      (fun k => (W.get k).site) Finset.univ (doubled W) := by
  let x := fun k => (W.get k).site
  let f := fun k => (W.get k).dir
  rw [← mean_labels i j ν R _ _ (Finset.subset_univ (doubled W))]
  have h1 : ∀ σ, value i j ν R W σ = value i j ν R (labels f x Finset.univ (doubled W)) σ := by
    intro σ
    rw [value_prod]
    conv_rhs => rw [value,labels,List.map_map,Finset.prod_map_toList]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [doubled,f,x]
  exact congrArg Complex.re (integral_congr_ae (.of_forall h1))

theorem Table.admissible (hW : Table i κ L R W) :
    Admissible i (fun k => (W.get k).dir) (doubled W) := by
  refine ⟨fun k => (hW.good _ (List.get_mem W k)).1,fun k hk => ?_⟩
  exact (hW.good _ (List.get_mem W k)).2 (Finset.mem_filter.mp hk).2

theorem Table.scattered (hW : Table i κ L R W) :
    Scattered κ L R (fun k => (W.get k).site) := by
  refine ⟨fun k => hW.size _ (List.get_mem W k),fun k l hkl => ?_⟩
  rcases lt_or_gt_of_ne hkl with h | h
  · exact List.pairwise_iff_get.mp hW.gap _ _ h
  · rw [dist_comm]
    exact List.pairwise_iff_get.mp hW.gap _ _ h

theorem Table.append (hV : Table i κ L R V) (hW : Table i κ L R W)
    (h : ∀ d ∈ V, ∀ e ∈ W, κ * R ≤ dist d.site e.site) :
    Table i κ L R (V ++ W) :=
  ⟨fun d hd => (List.mem_append.mp hd).elim (hV.good d) (hW.good d),
    fun d hd => (List.mem_append.mp hd).elim (hV.size d) (hW.size d),
    List.pairwise_append.mpr ⟨hV.gap,hW.gap,h⟩⟩

theorem Table.sublist (hW : Table i κ L R W) (hp : V.Sublist W) : Table i κ L R V :=
  ⟨fun d hd => hW.good d (hp.subset hd),fun d hd => hW.size d (hp.subset hd),
    hW.gap.sublist hp⟩

theorem Table.perm (hW : Table i κ L R W) (hp : W.Perm V) : Table i κ L R V :=
  ⟨fun d hd => hW.good d (hp.mem_iff.mpr hd),fun d hd => hW.size d (hp.mem_iff.mpr hd),
    hW.gap.perm hp fun {_ _} h => by rwa [dist_comm]⟩

theorem Table.mono (hW : Table i κ L R W) {κ' L' : ℝ} (hκ : κ' ≤ κ) (hL : L ≤ L') :
    Table i κ' L' R W :=
  ⟨hW.good,fun d hd => (hW.size d hd).trans (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)),
    hW.gap.imp fun {_ _} h => (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)).trans h⟩

theorem Table.move (hW : Table i κ L R W) {θ : Site → Site} (hθ : Isometry θ) {L' : ℝ}
    (h : ∀ d ∈ W, ‖θ d.site‖ ≤ L' * R) : Table i κ L' R (W.map (Label.push θ)) := by
  refine ⟨?_,?_,List.pairwise_map.mpr (hW.gap.imp fun {d e} hde => ?_)⟩
  · rintro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact hW.good d hd
  · rintro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact h d hd
  · exact hde.trans_eq (hθ.dist_eq _ _).symm

theorem Table.flip (hW : Table i κ L R W) : Table i κ L R (W.map Label.flip) := by
  refine ⟨?_,?_,List.pairwise_map.mpr hW.gap⟩
  · rintro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact (hW.good d hd).flip
  · rintro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact hW.size d hd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
