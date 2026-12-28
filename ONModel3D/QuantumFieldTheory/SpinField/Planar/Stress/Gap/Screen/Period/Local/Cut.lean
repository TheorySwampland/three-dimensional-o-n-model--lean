module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Mass

/-!
# Internal edges and free angle averages on a chart
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local


open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian

open Construction Construction.WallGate
open Critical.Cut (box_subset)
open Construction.Displacement (add_mem step_mem)

open XY.Current (internalBonds mem_internal)
open Twist
open Critical (mem_box_norm)
open NonGaussian.Threshold (betaChi_pos)

section

variable {I V : Type} [Fintype I] [Fintype V]

/-- The additional spins carry independent probability measures. -/
theorem integral_restrict (j : I ↪ V) (G : (I → Circle) → ℝ) :
    (∫ σ, G (σ ∘ j) ∂XY.product V) = ∫ η, G η ∂XY.product I := by
  rw [← (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding,
    ← (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding]
  exact Angle.Transport.integral_restrict (N := 2) j (fun η => G (XY.points I η))

theorem average_restrict (j : I ↪ V) (W G : (I → Circle) → ℝ) :
    Twist.average (fun σ => W (σ ∘ j)) (fun σ => G (σ ∘ j)) = Twist.average W G :=
  congrArg₂ (· / ·) (integral_restrict j (fun η => G η * W η)) (integral_restrict j W)

variable [DecidableEq I] [DecidableEq V]

theorem pinned_restrict (j : I ↪ V) (S : Finset I) (W : (I → Circle) → ℝ) (a : V → Circle) :
    pinned (S.map j) (fun σ => W (σ ∘ j)) a = pinned S W (a ∘ j) := by
  refine Eq.trans ?_ (integral_restrict j (fun η => W (fixAngles S (a ∘ j) η)))
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  apply congrArg W
  funext i
  simp [fixAngles]

theorem pinBound_restrict (j : I ↪ V) {S T : Finset I} {W : (I → Circle) → ℝ} {C : ℝ}
    (h : PinBound W S T C) :
    PinBound (fun σ => W (σ ∘ j)) (S.map j) (T.map j) C := by
  intro a ha hb
  rw [← Finset.map_union, pinned_restrict, pinned_restrict]
  exact h (a ∘ j) (fun i hi => ha (j i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    (fun i hi => hb (j i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩))

end

variable {V E : Type} {u v : E → V} {φ ψ : Site → V} {N M r s : ℕ}
  {x y : Site} {X Y : Observable}

section

variable [DecidableEq V]

/-- Retain precisely the edges with both endpoints in the chart. -/
def keep (u v : E → V) (φ : Site → V) (N : ℕ) (e : E) : ℝ :=
  if u e ∈ (box N).image φ ∧ v e ∈ (box N).image φ then betaChi else 0

namespace Chart

private theorem plus_mem (hN : 0 < N) {a : Site} (ha : a ∈ box (N-1)) (i : Fin 3) :
    a + Pi.single i 1 ∈ box N := by
  have hb : (N-1)+1 ≤ N := by omega
  exact box_subset hb (add_mem ha (step_mem i))

private theorem minus_mem (hN : 0 < N) {a : Site} (ha : a ∈ box (N-1)) (i : Fin 3) :
    a - Pi.single i 1 ∈ box N := by
  have hb : (N-1)+1 ≤ N := by omega
  have hs : (-Pi.single i 1 : Site) ∈ box 1 := by
    rw [mem_box_norm, norm_neg]
    exact mem_box_norm.mp (step_mem i)
  rw [sub_eq_add_neg]
  exact box_subset hb (add_mem ha hs)

theorem pair_mem (h : Chart u v φ N) (hN : 0 < N) (e : E)
    (he : u e ∈ (box (N-1)).image φ ∨ v e ∈ (box (N-1)).image φ) :
    u e ∈ (box N).image φ ∧ v e ∈ (box N).image φ := by
  have hm := box_subset (Nat.sub_le N 1)
  rcases he with hu | hv
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hu
    obtain ⟨i, hi⟩ := h.outgoing a (hm ha) e he.symm
    exact ⟨Finset.mem_image.mpr ⟨a, hm ha, he⟩, Finset.mem_image.mpr
      ⟨_, plus_mem hN ha i, hi.symm⟩⟩
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hv
    obtain ⟨i, hi⟩ := h.incoming a (hm ha) e he.symm
    exact ⟨Finset.mem_image.mpr ⟨_, minus_mem hN ha i, hi.symm⟩,
      Finset.mem_image.mpr ⟨a, hm ha, he⟩⟩

variable [Fintype E]

theorem graph (h : Chart u v φ N) (z : V → Circle) :
    graphWeight u v (keep u v φ N) z =
      graphWeight (Angle.start (box N)) (Angle.stop (box N)) (fun _ => betaChi) (z ∘ h.embed) := by
  let B := ↥(internalBonds (box N))
  have he (d : B) := h.edge d.val.1 (mem_internal.mp d.property).1 d.val.2
  choose k hk using fun d => (he d).exists
  have hu (d : B) : u (k d) = h.embed (Angle.start (box N) d) := (hk d).1
  have hv (d : B) : v (k d) = h.embed (Angle.stop (box N) d) := (hk d).2
  unfold graphWeight
  apply congrArg Real.exp
  simp only [keep, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun d _ => k d) ?_ ?_ ?_ ?_
  · intro d _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
      ⟨_, (mem_internal.mp d.property).1, (hk d).1.symm⟩, Finset.mem_image.mpr
      ⟨_, (mem_internal.mp d.property).2, (hk d).2.symm⟩⟩
  · intro d _ f _ hdf
    apply Angle.Transport.bond_injective (box N)
    apply Sym2.map.injective h.embed.injective
    change s(h.embed (Angle.start (box N) d), h.embed (Angle.stop (box N) d)) =
      s(h.embed (Angle.start (box N) f), h.embed (Angle.stop (box N) f))
    rw [← hu, ← hv, ← hu, ← hv, hdf]
  · intro e hm
    obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨a, ha, hu⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hv⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi⟩ := h.outgoing a ha e hu.symm
    have hb' : b = a + Pi.single i 1 :=
      h.inj (box_subset (Nat.le_succ N) hb) (add_mem ha (step_mem i)) (hv.trans hi)
    have ht : a + Pi.single i 1 ∈ box N := hb' ▸ hb
    let d : B := ⟨(a,i), mem_internal.mpr ⟨ha, ht⟩⟩
    exact ⟨d, Finset.mem_univ _, (he d).unique (hk d) ⟨hu.symm, hi⟩⟩
  · intro d _
    rw [hu, hv]
    rfl

/-- The induced graph law, with the unused coordinates left independent. -/
theorem graph_induced (h : Chart u v φ N) :
    graphWeight u v (keep u v φ N) = fun z =>
      induced betaChi ⟨0, origin_mem N⟩ (box N) (z ∘ h.embed) := by
  funext z
  rw [h.graph]
  exact congrFun (Thin.Field.W_eq_induced (Ω := box N) ⟨0,origin_mem N⟩) (z ∘ h.embed)

theorem graph_agree (z w : V → Circle)
    (he : ∀ i ∈ (box N).image φ, z i = w i) :
    graphWeight u v (keep u v φ N) z = graphWeight u v (keep u v φ N) w := by
  refine graphWeight_congr _ _ _ (fun e hn => ?_)
  have hm : u e ∈ (box N).image φ ∧ v e ∈ (box N).image φ :=
    of_not_not fun h => hn (ite_eq_right h)
  exact ⟨he _ hm.1, he _ hm.2⟩

omit [Fintype E] in
theorem map_region (h : Chart u v φ N) {S : Finset Site} (hs : S ⊆ box N) :
    (region (box N) S).map h.embed = S.image φ := by
  ext i
  constructor
  · intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_image.mpr ⟨_,mem_region.mp ha,rfl⟩
  · intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_map.mpr ⟨⟨_,hs ha⟩,mem_region.mpr ha,rfl⟩

variable [Fintype V]

theorem pin (h : Chart u v φ N) {S T : Finset Site} {C : ℝ} (hs : S ⊆ box N)
    (ht : T ⊆ box N) (hc : Cost betaChi (box N) S T C) :
    PinBound (graphWeight u v (keep u v φ N)) (S.image φ) (T.image φ) C := by
  rw [h.graph_induced, ← h.map_region hs, ← h.map_region ht]
  exact pinBound_restrict h.embed (hc.pinBound _ (Finset.Subset.refl _))

theorem average (h : Chart u v φ N) (hc : Continuous X)
    (hl : DependsOn X (box N : Set Site)) :
    Twist.average (graphWeight u v (keep u v φ N)) (read φ X) =
      ∫ σ, X σ ∂(volumeLaw betaChi (box N) 0 (exterior 0)).toMeasure := by
  have he : read φ X = fun σ => sample (box N) X (σ ∘ h.embed) :=
    funext (read_sample hl)
  rw [h.graph_induced, he, average_restrict]
  exact average_induced betaChi _ (Finset.Subset.refl _) hc hl

end Chart

end

/-!
## Simultaneous cuts for separated charts

The ambient graph is arbitrary outside the charts. Only the intrinsic
pinning costs of the retained free cubes enter the bound.
-/

variable {I : Type} [Fintype I] {f : I → Site → V}

section

variable [DecidableEq V]

def joined (f : I → Site → V) (D : Finset Site) : Finset V :=
  Finset.univ.biUnion fun i => D.image (f i)

def cuts (u v : E → V) (f : I → Site → V) (N : ℕ) (e : E) : ℝ :=
  ∑ i, keep u v (f i) N e

variable {a : V} {D : Finset Site}

theorem mem_joined : a ∈ joined f D ↔ ∃ i, a ∈ D.image (f i) := by
  simp only [joined, Finset.mem_biUnion, Finset.mem_univ, true_and]

omit [Fintype I] in
theorem unique (hd : Pairwise fun i j => Disjoint ((box N).image (f i)) ((box N).image (f j)))
    {i j : I} (hi : a ∈ (box N).image (f i)) (hj : a ∈ (box N).image (f j)) : i = j :=
  Classical.byContradiction fun h => Finset.disjoint_left.mp (hd h) hi hj

theorem inter (hd : Pairwise fun i j => Disjoint ((box N).image (f i)) ((box N).image (f j)))
    (hm : D ⊆ box N) (i : I) :
    joined f D ∩ (box N).image (f i) = D.image (f i) := by
  ext a
  constructor
  · intro h
    obtain ⟨hu, hi⟩ := Finset.mem_inter.mp h
    obtain ⟨j,hj⟩ := mem_joined.mp hu
    exact unique hd (Finset.image_mono (f j) hm hj) hi ▸ hj
  · intro h
    exact Finset.mem_inter.mpr ⟨mem_joined.mpr ⟨i,h⟩, Finset.image_mono (f i) hm h⟩

theorem cuts_single (hd : Pairwise fun i j =>
    Disjoint ((box N).image (f i)) ((box N).image (f j))) {i : I} {e : E}
    (hu : u e ∈ (box N).image (f i)) : cuts u v f N e = keep u v (f i) N e := by
  refine Finset.sum_eq_single i ?_ (fun h => (h (Finset.mem_univ _)).elim)
  intro j _ hne
  exact ite_eq_right fun h => hne (unique hd h.1 hu)

theorem cuts_separate (h : ∀ i, Chart u v (f i) N)
    (hd : Pairwise fun i j => Disjoint ((box N).image (f i)) ((box N).image (f j)))
    (hr : r < N) :
    Twist.Separates u v (fun _ => betaChi) (cuts u v f N)
      (joined f (box r)) (joined f (box N) \ joined f (cubeWall N))
      (joined f (cubeWall N)) := by
  have hN : 0 < N := by omega
  have sub : box r ⊆ box N := box_subset hr.le
  have hw : cubeWall N ⊆ box N := Finset.sdiff_subset
  have he {e : E} (hne : cuts u v f N e ≠ 0) :
      ∃ i, u e ∈ (box N).image (f i) ∧ v e ∈ (box N).image (f i) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i, of_not_not (fun hn => hi (ite_eq_right hn))⟩
  have ho {a : V} (ha : a ∈ joined f (box N) \ joined f (cubeWall N)) :
      ∃ i, a ∈ (box (N-1)).image (f i) := by
    obtain ⟨hu, ht⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨i,hi⟩ := mem_joined.mp hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨i, Finset.mem_image.mpr ⟨x,?_,rfl⟩⟩
    by_contra hn
    exact ht (mem_joined.mpr ⟨i,Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩,rfl⟩⟩)
  constructor
  · intro a ha
    obtain ⟨i,hi⟩ := mem_joined.mp ha
    have hi' := Finset.image_mono (f i) sub hi
    refine Finset.mem_sdiff.mpr ⟨mem_joined.mpr ⟨i,hi'⟩, fun ht => ?_⟩
    have ht' := Finset.mem_inter.mpr ⟨ht,hi'⟩
    rw [inter hd hw] at ht'
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp ht'
    obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp hi
    have heq : b = c := (h i).inj (box_subset (Nat.le_succ N) (hw hb))
      (box_subset (Nat.le_succ N) (sub hc)) (hb'.trans hc'.symm)
    exact (Finset.mem_sdiff.mp hb).2 (heq.symm ▸ box_subset (by omega : r ≤ N-1) hc)
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy
  · intro e
    exact Finset.sum_nonneg fun _ _ => ite_nonneg betaChi_pos.le le_rfl
  · intro e
    by_cases hz : cuts u v f N e = 0
    · exact hz.trans_le betaChi_pos.le
    obtain ⟨i,hu,hv⟩ := he hz
    rw [cuts_single hd hu, keep, ite_eq_left ⟨hu,hv⟩]
  · intro e hne
    obtain ⟨i,hu,hv⟩ := he hne
    have hm : joined f (box N) ⊆
        (joined f (box N) \ joined f (cubeWall N)) ∪ joined f (cubeWall N) := by
      intro a ha
      by_cases ht : a ∈ joined f (cubeWall N) <;> simp [ht, ha]
    exact ⟨hm (mem_joined.mpr ⟨i,hu⟩),hm (mem_joined.mpr ⟨i,hv⟩)⟩
  · intro e hinc
    have hi : ∃ i, u e ∈ (box (N-1)).image (f i) ∨ v e ∈ (box (N-1)).image (f i) := by
      rcases hinc with hu | hv
      · obtain ⟨i,hi⟩ := ho hu
        exact ⟨i,.inl hi⟩
      · obtain ⟨i,hi⟩ := ho hv
        exact ⟨i,.inr hi⟩
    obtain ⟨i,hi⟩ := hi
    have hp := (h i).pair_mem hN e hi
    exact (cuts_single hd hp.1).trans (ite_eq_left hp)

variable [Fintype E]

theorem cuts_weight (u v : E → V) (f : I → Site → V) (N : ℕ) :
    graphWeight u v (cuts u v f N) = fun z => ∏ i, graphWeight u v (keep u v (f i) N) z := by
  funext z
  simp only [graphWeight, cuts, Finset.sum_mul]
  rw [Finset.sum_comm, Real.exp_sum]

end

variable [Fintype V] [Fintype E]
variable {C : ℝ}

/-- Delete all exterior edges of the disjoint charts in one comparison. -/
theorem product_of_le [DecidableEq V] (h : ∀ i, Chart u v (f i) (4*s))
    (hd : Pairwise fun i j => Disjoint ((box (4*s)).image (f i)) ((box (4*s)).image (f j)))
    (hr : r ≤ s) (hs : 0 < s)
    (hc : Cost betaChi (box (4*s)) (box r) (cubeWall (4*s)) C) (hp : 0 < C)
    {F : I → Observable} (hf : ∀ i, Continuous (F i))
    (hl : ∀ i, DependsOn (F i) (box r : Set Site)) (hn : ∀ i σ, 0 ≤ F i σ) :
    Twist.average (graphWeight u v (fun _ => betaChi)) (fun σ => ∏ i, read (f i) (F i) σ) ≤
      (∏ _i : I, C) * ∏ i, ∫ σ, F i σ ∂(freeCube s).toMeasure := by
  have hsub : box r ⊆ box (4*s) := box_subset (by omega)
  have hu := product_upper (cuts_separate h hd (by omega : r < 4*s))
    (D := fun i => (box (4*s)).image (f i))
    (W := fun i => graphWeight u v (keep u v (f i) (4*s)))
    (F := fun i => read (f i) (F i))
    (C := fun _ => C) hd
    (fun _ => continuous_graphWeight _ _ _) (fun _ => graphWeight_pos _ _ _)
    (fun _ => Chart.graph_agree) (cuts_weight _ _ _ _) (fun _ => hp)
    (fun i => by
      rw [inter hd hsub, inter hd (show cubeWall (4*s) ⊆ box (4*s) from Finset.sdiff_subset)]
      exact (h i).pin hsub Finset.sdiff_subset hc)
    (fun i => continuous_read _ (hf i)) (fun i _ => hn i _)
    (fun i => by
      rw [inter hd hsub]
      exact fun z w he => read_agree (hl i) z w fun a ha =>
        he _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  exact hu.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    (h i).average (hf i) ((hl i).mono (Finset.coe_subset.mpr hsub))))

theorem Chart.upper_of_le (h : Chart u v φ N) (hr : r ≤ s) (hs : 0 < s) (hN : 4*s ≤ N)
    (hc : Cost betaChi (box (4*s)) (box r) (cubeWall (4*s)) C) (hp : 0 < C)
    (hf : Continuous X) (hl : DependsOn X (box r : Set Site)) (hn : ∀ σ, 0 ≤ X σ) :
    Twist.average (graphWeight u v (fun _ => betaChi)) (read φ X) ≤
      C * ∫ σ, X σ ∂(freeCube s).toMeasure := by
  classical
  have he := product_of_le (f := fun _ : Unit => φ) (fun _ => h.mono hN)
    (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim) hr hs hc hp
    (F := fun _ => X) (fun _ => hf) (fun _ => hl) (fun _ => hn)
  simpa only [Fintype.prod_unique] using he

theorem Chart.upper (h : Chart u v φ N) (hs : 0 < s) (hN : 4*s ≤ N)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C) (hp : 0 < C)
    (hf : Continuous X) (hl : DependsOn X (box s : Set Site)) (hn : ∀ σ, 0 ≤ X σ) :
    Twist.average (graphWeight u v (fun _ => betaChi)) (read φ X) ≤
      C * ∫ σ, X σ ∂(freeCube s).toMeasure :=
  h.upper_of_le le_rfl hs hN hc hp hf hl hn

theorem two [DecidableEq V] (h : Chart u v φ (4*s)) (h' : Chart u v ψ (4*s))
    (hd : Disjoint ((box (4*s)).image φ) ((box (4*s)).image ψ)) (hs : 0 < s)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C) (hp : 0 < C)
    (hcX : Continuous X) (hcY : Continuous Y)
    (hX : DependsOn X (box s : Set Site)) (hY : DependsOn Y (box s : Set Site))
    (hnX : ∀ σ, 0 ≤ X σ) (hnY : ∀ σ, 0 ≤ Y σ) :
    Twist.average (graphWeight u v (fun _ => betaChi)) (fun σ => read φ X σ * read ψ Y σ) ≤
      C^2 * ((∫ σ, X σ ∂(freeCube s).toMeasure) * ∫ σ, Y σ ∂(freeCube s).toMeasure) := by
  let g : Bool → Site → V := fun i => if i then φ else ψ
  let F : Bool → Observable := fun i => if i then X else Y
  have hg (i : Bool) : Chart u v (g i) (4*s) := by
    cases i
    · exact h'
    · exact h
  have hd' : Pairwise fun i j => Disjoint ((box (4*s)).image (g i)) ((box (4*s)).image (g j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd.symm
    · exact hd
    · exact (hij rfl).elim
  have he := product_of_le hg hd' le_rfl hs hc hp (F := F)
    (fun i => by cases i; exact hcY; exact hcX)
    (fun i => by cases i; exact hY; exact hX)
    (fun i => by cases i; exact hnY; exact hnX)
  simpa only [Fintype.prod_bool, F, g, Bool.false_eq_true, ↓reduceIte, sq] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local
end
