module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Small

/-! # Disjoint groups of private heights

Select the nearest complete-grid report at each lattice point of
a middle third. A perturbation of the selected heights is confined
to the corresponding shell. This also separates the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


namespace Band

variable {I : Type} {N : Nets} {r L n : ℕ} {ω : Nets.Sample} {b e f : Bool}
    {c v x z : Site} {j : I → Nets.Label} {A : Finset I} {i l : Fin n}

def rows (N : Nets) (ω : Nets.Sample) (c : Site) (L : ℕ) (v : Site)
    (j : I → Nets.Label) (A : Finset I) (e : Bool) : Finset I :=
  if e then outerRows N ω c L v j A else innerRows N ω c L v j A

open scoped Classical in
def group (N : Nets) (ω : Nets.Sample) (b : Bool) (c : Site) (L : ℕ) (v : Site)
    (e : Bool) (i : Fin n) : Finset Site :=
  ((ball c L v 3).filter (mid (center c L v) (width L) e i)).image (nearestSite N ω b)

def groups (N : Nets) (ω : Nets.Sample) (b : Bool) (c : Site) (L : ℕ) (v : Site)
    (w : Point 2) (e : Bool) (i : Fin n) : Finset Site :=
  selected N.k N.D w (group N ω b c L v e i)

structure Space (N : Nets) (b : Bool) (L n : ℕ) : Prop where
  positive : 0 < N.D
  lengths : ∀ d, N.length d ≤ (3:ℝ)/10 * width L
  large : 3 ≤ margin n * width L
  small : 2 * (N.length b / N.k) + 16 * (N.length b * N.D) ≤ margin n * width L / 3

theorem rows_subset : rows N ω c L v j A e ⊆ A := by
  intro i hi
  unfold rows at hi
  split at hi
  · exact (mem_outerRows.mp hi).1
  exact (mem_innerRows.mp hi).1

theorem rows_cover (p : Panel N r ω b j A c L v) (h : Space N b L n)
    (hx : mid (center c L v) (width L) e i x) :
    ∃ u ∈ rows N ω c L v j A e, j u = (b,nearestSite N ω b x) := by
  have ha := main_bounds (mid_main hx)
  have hw : 0 < (width L : ℝ) := by exact_mod_cast width_pos L
  cases e
  · refine p.interior_cover (mid_ball hx) h.lengths ?_
    norm_num [unit] at ha
    linarith
  refine p.exterior_cover (mid_ball hx) h.lengths ?_
  norm_num [unit] at ha
  exact ha.1.le

theorem rows_fixed (h : Space N b L n) {u : I}
    (hu : u ∈ rows N ω c L v j A e) (hx : x ∈ N.footprint r ω (j u)) :
    ¬main (center c L v) (width L) (!e) i x := by
  intro hz
  have ha := main_bounds hz
  have hw : 0 < (width L : ℝ) := by exact_mod_cast width_pos L
  cases e
  · have hl := inner_rows_support h.lengths (show u ∈ innerRows N ω c L v j A from hu) hx
    norm_num [unit] at ha
    linarith
  have hl := outer_rows_support h.lengths (show u ∈ outerRows N ω c L v j A from hu) hx
  norm_num [unit] at ha
  linarith

open scoped Classical in
theorem mem_group : z ∈ group N ω b c L v e i ↔
    ∃ x, mid (center c L v) (width L) e i x ∧ nearestSite N ω b x = z := by
  rw [group,Finset.mem_image]
  refine exists_congr fun x => and_congr ?_ Iff.rfl
  rw [Finset.mem_filter]
  exact ⟨And.right,fun hx => ⟨mid_ball hx,hx⟩⟩

theorem group_nonempty (N : Nets) (ω : Nets.Sample) (b : Bool) (c : Site) (v : Site)
    (h : 3 ≤ margin n * width L) (e : Bool) (i : Fin n) :
    (group N ω b c L v e i).Nonempty := by
  obtain ⟨x,hx⟩ := exists_mid (center c L v) h e i
  exact ⟨_,mem_group.mpr ⟨x,hx,rfl⟩⟩

theorem group_touches (p : Panel N r ω b j A c L v) (hz : z ∈ group N ω b c L v e i) :
    touches N r ω c L v (b,z) := by
  obtain ⟨x,hx,rfl⟩ := mem_group.mp hz
  exact ⟨x,nearestSite_mem N ω b (p.in_box (mid_ball hx)),mid_ball hx⟩

theorem outside (h : Space N b L n) (ω : Nets.Sample)
    (hz : ¬main (center c L v) (width L) e i z)
    (hy : x ∈ group N ω b c L v e i) :
    8 ≤ ‖Height.point N.k N.D (nearestSite N ω b z) - Height.point N.k N.D x‖ := by
  obtain ⟨y,hmid,rfl⟩ := mem_group.mp hy
  by_contra! hn
  apply hz
  apply near_main hmid
  let a := nearestSite N ω b z
  let d := nearestSite N ω b y
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed z) (N.point ω (b,a))
    (Grid.embed y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (N.point ω (b,a)) (N.point ω (b,d))
    (Grid.embed y)
  rw [norm_sub_rev (N.point ω (b,d)) (Grid.embed y)] at h₂
  have hp := mul_pos (N.length_pos b) h.positive
  have h₃ : ‖N.point ω (b,a) - N.point ω (b,d)‖ ≤ N.length b * N.D * 16 := by
    rw [point_delta N ω b a d h.positive,norm_smul,Real.norm_of_nonneg hp.le]
    refine mul_le_mul_of_nonneg_left ((Grid.turn_le _ _).trans ?_) hp.le
    unfold a d
    linarith only [hn]
  rw [← Grid.norm_embed,Grid.embed_sub]
  unfold a at h₁
  unfold a d at h₂ h₃
  linarith only [h₁,h₂,h₃,h.small,nearestSite_bound N ω b z,nearestSite_bound N ω b y]

theorem groups_disjoint (h : Space N b L n) (ω : Nets.Sample) (c v : Site)
    (w : Point 2) (hno : ¬(e = f ∧ i = l)) :
    Disjoint (groups N ω b c L v w e i) (groups N ω b c L v w f l) := by
  apply selected_disjoint
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := mem_group.mp hx
  exact outside h ω (fun hzl => hno (unique (mid_main hz) hzl)) hy

theorem groups_pairwise (h : Space N b L n) (ω : Nets.Sample) (c v : Site)
    (w : Point 2) (e : Bool) :
    Pairwise fun i l : Fin n =>
      Disjoint (groups N ω b c L v w e i) (groups N ω b c L v w e l) :=
  fun _ _ hne => groups_disjoint h ω c v w fun he => hne he.2

theorem groups_fixed (h : Space N b L n) (ω : Nets.Sample) (w : Point 2)
    (hz : ¬main (center c L v) (width L) e i z) :
    Height.Minimum.slope (groups N ω b c L v w e i)
      (Height.point N.k N.D (nearestSite N ω b z) - w) = 0 :=
  selected_far _ _ _ fun _ hx => outside h ω hz hx

theorem groups_lower (N : Nets) (ω : Nets.Sample) (b : Bool) (w : Point 2)
    (hz : mid (center c L v) (width L) e i z) :
    1 ≤ Height.Minimum.slope (groups N ω b c L v w e i)
      (Height.point N.k N.D (nearestSite N ω b z) - w) :=
  selected_plateau _ _ _ (mem_group.mpr ⟨z,hz,rfl⟩)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
