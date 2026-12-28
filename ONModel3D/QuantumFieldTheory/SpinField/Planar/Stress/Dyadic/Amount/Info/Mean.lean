module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Physical

/-!
# Paying the local score from the pinned projection tests

The pin sets have cardinality bounded independently of the block
width. All noise variables are integrated under their original laws.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

section

variable (c : Site) (L : ℕ) {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (T : Ω → I × Fin 2 → Observable)
    (ht : ∀ η i, Measurable (T η i))
    (hm : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => T p.1 i p.2)
    (v : Site)

def pinCost : ℝ := (2 : ℝ) ^ (box 3).card

theorem pinCost_pos : 0 < pinCost := by unfold pinCost; positivity

theorem pinsets_card : ((pinsets v).card : ℝ) ≤ pinCost := by
  unfold pinsets pinCost
  rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  refine pow_le_pow_right₀ one_le_two ?_
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (Finset.card_map ..)

local notation "Z" => SpinConfiguration 2 × Ω × (I × Fin 2 → ℝ)

private theorem swap_noise :
    MeasurePreserving (fun p : Z => (p.2.1,p.1,p.2.2)) ((law (center c L v) (5 * width L)).toMeasure.prod (π.prod (Grid.noise I)))
      (π.prod (dataLaw c L v I)) := by
  let μ := (law (center c L v) (5 * width L)).toMeasure
  have hp : MeasurePreserving Prod.swap (μ.prod π) (π.prod μ) :=
    Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc π μ (Grid.noise I)).comp
    ((hp.prod (MeasurePreserving.id (Grid.noise I))).comp
      ((measurePreserving_prodAssoc μ π (Grid.noise I)).symm _))

include hm in
theorem mean_mark {ξ : ℝ} (hξ : 0 ≤ ξ)
    (h : ∀ J ∈ pinsets v, (∫ η, meanGap c L (T η) (ht η) v J ∂π) ≤ ξ) :
    (∫ σ, ∫ p, mark c L (T p.1) (ht p.1) (output (T p.1) (σ,p.2)) v σ
      ∂π.prod (Grid.noise I) ∂(law (center c L v) (5 * width L)).toMeasure) ≤
        pinCost * ξ := by
  let g := fun p : Ω × SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
    output (T p.1) p.2
  have hg : Measurable g :=
    Measurable.of_eval fun i => ((hm i).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply _).comp measurable_snd.snd)
  let f := fun p : Ω × SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
    mark c L (T p.1) (ht p.1) (g p) v p.2.1
  have hf : Test f 1 := by
    refine ⟨measurable_mark c L v (R := fun p : Ω × SpinConfiguration 2 × (I × Fin 2 → ℝ) => T p.1) (fun p => ht p.1)
      (fun i => (hm i).comp (measurable_fst.fst.prodMk measurable_snd))
      hg measurable_snd.fst, fun p => ?_⟩
    have hh : f p ∈ Set.Icc (0 : ℝ) 1 := mark_range ..
    exact (abs_of_nonneg hh.1).trans_le hh.2
  let F := fun J (p : Ω × SpinConfiguration 2 × (I × Fin 2 → ℝ)) =>
    localGap c L (T p.1) (ht p.1) (g p) v J p.2.1
  have hF (J) : Test (F J) 2 :=
    localGap_test c L v J (S := fun p : Ω × SpinConfiguration 2 × (I × Fin 2 → ℝ) => T p.1) (fun p => ht p.1)
      (fun i => (hm i).comp (measurable_fst.fst.prodMk measurable_snd))
      hg measurable_snd.fst
  have hp := swap_noise (I := I) c L π v
  have hi := hf.integrable (π.prod (dataLaw c L v I))
  have he : (∫ p, f p ∂π.prod (dataLaw c L v I)) =
      ∫ σ, ∫ p, mark c L (T p.1) (ht p.1) (output (T p.1) (σ,p.2)) v σ
        ∂π.prod (Grid.noise I) ∂(law (center c L v) (5 * width L)).toMeasure := by
    have hq := integral_map_of_stronglyMeasurable (μ := ((law (center c L v) (5 * width L)).toMeasure.prod (π.prod (Grid.noise I)))) hp.measurable hf.1.stronglyMeasurable
    rw [hp.map_eq] at hq
    exact hq.trans (integral_prod _ (hp.integrable_comp_of_integrable hi))
  rw [← he]
  have hu (J : Finset Site) (_ : J ∈ pinsets v) :=
    (hF J).integrable (π.prod (dataLaw c L v I))
  refine (integral_mono hi (integrable_finsetSum _ hu) ?_).trans ?_
  · intro p
    exact (min_le_right _ _).trans (div_le_self
      (Finset.sum_nonneg (fun _ _ => localGap_nonneg ..)) one_le_two)
  · rw [integral_finsetSum _ hu]
    refine (Finset.sum_le_card_nsmul _ _ ξ ?_).trans ?_
    · intro J hJ
      rw [integral_prod _ (hu J hJ)]
      exact h J hJ
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (pinsets_card v) hξ

end

open QFTInfra.Foundation Height.Distance
open scoped Classical

variable {I : Type} (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)

def atHeight (w : Point 2) (η : Height.Table) :=
  kept N W ν r ω b j A (Height.level N.k N.D (w,η))

private theorem lift_profile (f : Profile → Observable)
    (hf : Measurable fun p : Profile × SpinConfiguration 2 => f p.1 p.2)
    (k : ℕ) (D : ℝ) (w : Point 2) :
    Measurable fun p : Height.Table × SpinConfiguration 2 =>
      f (Height.level k D (w,p.1)) p.2 := by
  have hh : Measurable (Height.level k D) := Measurable.of_eval (Height.measurable_level k D)
  have hg : Measurable fun p : Height.Table × SpinConfiguration 2 =>
      (Height.level k D (w,p.1),p.2) :=
    (hh.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  exact hf.comp hg

theorem measurable_atHeight (w : Point 2) (i : I × Fin 2) :
    Measurable fun p : Height.Table × SpinConfiguration 2 =>
      atHeight N W ν r ω b j A w p.1 i p.2 :=
  lift_profile (fun x => kept N W ν r ω b j A x i)
    (measurable_kept N W ν r ω b j A i) N.k N.D w

variable {N r ω b j A} {c v : Site} {L : ℕ}

theorem Panel.enclosed (h : Panel N r ω b j A c L v) {i : I} (hi : i ∈ A) :
    N.footprint r ω (j i) ⊆ ball c L v 4 := by
  obtain ⟨x,hx,hx'⟩ := h.incident i hi
  intro u hu
  have hn : ‖u - x‖ ≤ (width L : ℝ) := by
    rw [← Grid.norm_embed,Grid.embed_sub]
    have hd := norm_sub_le_norm_sub_add_norm_sub (Grid.embed u) (N.point ω (j i)) (Grid.embed x)
    rw [norm_sub_rev (N.point ω (j i)) (Grid.embed x)] at hd
    linarith only [hd,(N.mem_footprint.mp hu).2,(N.mem_footprint.mp hx).2,h.fits (j i).1]
  have hm := (mem_move_box ..).mp hx'
  rw [ball,mem_move_box]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hm ⊢
  linarith only [hn,hm,norm_sub_le_norm_sub_add_norm_sub u x (center c L v)]

theorem Panel.local_window (h : Panel N r ω b j A c L v) (x : Profile) (u : I × Fin 2) :
    Local L (kept N W ν r ω b j A x u) := by
  unfold kept
  split
  · exact local_channel W ν r N.hk (N.length_four _) (h.fits _) _ _ _ _ _
  · exact ⟨∅,fun _ _ _ => rfl,fun _ hx => hx.elim⟩

theorem Panel.support (h : Panel N r ω b j A c L v) (x : Profile) (u : I × Fin 2) :
    DependsOn (kept N W ν r ω b j A x u) (ball c L v 4 : Set Site) := by
  unfold kept
  split
  · exact (N.channel_support_level W ν r ω (j u.1) (N.varying ω b x (j u.1)) none u.2).mono
      (Finset.coe_subset.mpr (h.enclosed ‹_›))
  · exact fun _ _ _ => rfl

variable [Fintype I]

private theorem mark_congr {S T : I × Fin 2 → Observable}
    {hS : ∀ i, Measurable (S i)} {hT : ∀ i, Measurable (T i)} {y z : I × Fin 2 → ℝ}
    (he : S = T) (hy : ∀ u, y u = z u ∨ S u = 0) :
    mark c L S hS y v = mark c L T hT z v := by
  subst T
  exact mark_ignore c L S hS y v z hy

def localMark (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label)
    (A : Finset I) (c : Site) (L : ℕ) (v : Site) (w : Point 2) (p : Input I) : Observable :=
  fun σ => mark c L (atHeight N W ν r ω b j A w p.1)
    (kept_measurable N W ν r ω b j A _) (output (atHeight N W ν r ω b j A w p.1) (σ,p.2)) v σ

variable (N r ω b j A c L v) (w : Point 2)

theorem localMark_range (p : Input I) (σ : SpinConfiguration 2) :
    localMark N W ν r ω b j A c L v w p σ ∈ Set.Icc (0 : ℝ) 1 :=
  mark_range ..

private theorem measurable_local_of {Ω : Type} [MeasurableSpace Ω]
    (T : Ω → I × Fin 2 → Observable) (ht : ∀ η i, Measurable (T η i))
    (hm : ∀ i, Measurable fun p : Ω × SpinConfiguration 2 => T p.1 i p.2) :
    Measurable (fun p : (Ω × (I × Fin 2 → ℝ)) × SpinConfiguration 2 =>
      mark c L (T p.1.1) (ht p.1.1) (output (T p.1.1) (p.2,p.1.2)) v p.2) := by
  let R : (Ω × (I × Fin 2 → ℝ)) × SpinConfiguration 2 → I × Fin 2 → Observable :=
    fun p => T p.1.1
  let y : (Ω × (I × Fin 2 → ℝ)) × SpinConfiguration 2 → I × Fin 2 → ℝ :=
    fun p => output (R p) (p.2,p.1.2)
  have hy : Measurable y :=
    Measurable.of_eval fun i => ((hm i).comp
      (measurable_fst.fst.prodMk measurable_snd)).add
      ((measurable_pi_apply i).comp measurable_fst.snd)
  exact measurable_mark c L v (R := R) (fun p => ht p.1.1)
    (fun i => (hm i).comp (measurable_fst.fst.fst.prodMk measurable_snd)) hy measurable_snd

theorem localMark_measurable :
    Measurable (Function.uncurry (localMark N W ν r ω b j A c L v w)) :=
  measurable_local_of (c := c) (L := L) (v := v) (atHeight N W ν r ω b j A w)
    (fun _ => kept_measurable N W ν r ω b j A _)
    (measurable_atHeight N W ν r ω b j A w)

theorem localMark_uses :
    Uses N b w j A (localMark N W ν r ω b j A c L v w) := by
  intro x y hh hz σ
  have hs : atHeight N W ν r ω b j A w x.1 = atHeight N W ν r ω b j A w y.1 := by
    funext i
    by_cases hi : i.1 ∈ A
    · have hv : N.varying ω b (Height.level N.k N.D (w,x.1)) (j i.1) =
          N.varying ω b (Height.level N.k N.D (w,y.1)) (j i.1) := by
        unfold Nets.varying
        split
        · exact hh _ hi ‹_›
        · rfl
      simp only [atHeight,kept,ite_eq_left hi,hv]
    · simp only [atHeight,kept,ite_eq_right hi]
  unfold localMark
  refine congrFun (mark_congr hs ?_) σ
  intro u
  by_cases hu : u.1 ∈ A
  · left
    exact congrArg₂ (· + ·) (congrFun (congrFun hs u) σ) (hz _ hu u.2)
  · right
    exact ite_eq_right hu

variable {N r ω b j A c L v}

theorem Panel.localMark_support (h : Panel N r ω b j A c L v) (p : Input I) :
    DependsOn (localMark N W ν r ω b j A c L v w p)
      (move (center c L v) (box (5 * width L)) : Set Site) := by
  have hh : ball c L v 4 ⊆ move (center c L v) (box (5 * width L)) := by
    intro x hx
    rw [mem_move_box]
    have hn := (mem_move_box ..).mp hx
    exact hn.trans (Nat.cast_le.mpr (by unfold width; omega))
  refine DependsOn.mono (Finset.coe_subset.mpr hh) ?_
  intro σ τ he
  have hy : output (atHeight N W ν r ω b j A w p.1) (σ,p.2) =
      output (atHeight N W ν r ω b j A w p.1) (τ,p.2) :=
    funext fun i => congrArg (· + p.2 i) (h.support W ν _ i he)
  unfold localMark
  rw [hy]
  exact mark_depends c L _ _ _ _ (h.local_window W ν _) he

theorem localMark_mean (N : Nets) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (h : ∀ J ∈ pinsets v, smallAt N W ν r ω b j A c L v w J ≤ ξ) :
    (∫ σ, ∫ p, localMark N W ν r ω b j A c L v w p σ ∂Height.uniform.prod (Grid.noise I)
      ∂(law (center c L v) (5 * width L)).toMeasure) ≤ pinCost * ξ :=
  mean_mark c L Height.uniform (atHeight N W ν r ω b j A w)
    (fun η => kept_measurable N W ν r ω b j A (Height.level N.k N.D (w,η)))
    (measurable_atHeight N W ν r ω b j A w) v hξ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
