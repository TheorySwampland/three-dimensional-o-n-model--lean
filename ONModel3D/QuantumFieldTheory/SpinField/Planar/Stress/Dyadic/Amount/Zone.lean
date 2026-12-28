module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cluster

/-!
# The complete color and two separated groups of true spins

The near case keeps the complete net around the old root and compares
with reports outside its neighborhood. In the far case the complete
net is needed around the inserted mark. Both statements hold before
averaging over the phase, noise and public heights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i j k : Label}
    {S T : Finset Label} {r n : ℕ}

/-- One complete color of the two physical grids. -/
def Complete (ω : Sample) (b : Bool) (i : Label) (S : Finset Label) : Prop :=
  ∀ j ∈ N.cut ω i, j.1 = b → j ∈ S

open scoped Classical in
def zone (r : ℕ) (ω : Sample) (i : Label) (inner : Bool) : Finset Site :=
  (box r).filter fun x => if inner then x ∈ N.region ω i 3 else x ∉ N.region ω i 40

theorem inner_zone (r : ℕ) (ω : Sample) (i : Label) (x : Site) :
    x ∈ N.zone r ω i true ↔ x ∈ box r ∧ x ∈ N.region ω i 3 := by
  simp [zone]

theorem outer_zone (r : ℕ) (ω : Sample) (i : Label) (x : Site) :
    x ∈ N.zone r ω i false ↔ x ∈ box r ∧ x ∉ N.region ω i 40 := by
  simp [zone]

theorem complete_patch (hi : i ∈ N.cut ω k) : N.Complete ω (!k.1) i (N.patch ω k) := by
  intro j hj he
  exact N.mem_patch.mpr ⟨N.cut_subset_larger hi hj,
    Or.inl (fun h => Bool.not_ne_self k.1 (he.symm.trans h))⟩

theorem complete_focus (hi : i ∈ N.cut ω k) (hs : N.patch ω k ⊆ S) (hj : i ∈ S) :
    N.Complete ω (!k.1) i (N.focus ω S ⟨i,hj⟩) := by
  intro l hl he
  exact Finset.mem_inter.mpr ⟨hs (N.complete_patch hi l hl he),hl⟩

theorem complete_meets {b : Bool} (h : N.Complete ω b i S) {x : Site}
    (hx : x ∈ N.footprint r ω j) (hc : x ∈ N.region ω i 40) (hb : j.1 = b) :
    j ∈ S :=
  h j (N.meets_cut hx hc) hb

theorem inside_zone (h : radius (N.point ω j - N.point ω i) ≤ N.width) :
    N.footprint r ω j ⊆ N.zone r ω i true := by
  intro x hx
  exact (N.inner_zone _ _ _ _).mpr ⟨(N.mem_footprint.mp hx).1,N.footprint_inside h hx⟩

theorem outside_zone (hi : i ∉ N.cut ω k)
    (h : radius (N.point ω j - N.point ω i) ≤ N.width) :
    N.footprint r ω j ⊆ N.zone r ω k false := by
  intro x hx
  exact (N.outer_zone _ _ _ _).mpr
    ⟨(N.mem_footprint.mp hx).1,N.footprint_outside hi h hx⟩

theorem included_position (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)
    (S : Finset Label) (i : ↥S) {q : Fin n → ↥S}
    (hq : Grid.Included (N.row W ν r ω k S i) (N.depth k.1) n q) (a : Fin n) :
    radius (N.point ω (q a) - N.point ω i) ≤ N.width := by
  obtain ⟨⟨hn,he⟩,_,hd⟩ := hq
  have ht := hd a ⟨0,hn⟩
  rw [he,N.row_zero,sub_zero,N.row_pos,Geometry.interaction_radius,
    Geometry.radius_smul (inv_pos.mpr (N.length_pos _)).le,inv_mul_le_iff₀ (N.length_pos _),
    depth,mul_div_cancel₀ _ (N.length_pos _).ne'] at ht
  exact ht

structure Separated (r : ℕ) (ω : Sample) (b : Bool) (i : Label)
    (inner : Bool) (S T : Finset Label) (q : Fin n → ↥T) : Prop where
  subset : T ⊆ S
  complete : N.Complete ω b i T
  measured : ∀ a, N.footprint r ω (q a) ⊆ N.zone r ω i inner
  extra : ∀ j ∈ S, j ∉ T → N.footprint r ω j ⊆ N.zone r ω i (!inner)

theorem near_separation (ν : Grid.Law) (r : ℕ) {ω : Sample} {k : Label}
    (hs : N.patch ω k ⊆ S) (i : ↥S) (hi : i.val ∈ N.cut ω k)
    {q : Fin n → ↥(N.focus ω S i)}
    (hq : Grid.Included (N.subrow W ν r ω k S i) (N.depth k.1) n q) :
    N.Separated r ω (!k.1) i true S (N.focus ω S i) q := by
  refine ⟨Finset.inter_subset_left,N.complete_focus hi hs i.property,?_,?_⟩
  · intro a
    exact N.inside_zone (N.included_position W ν r ω k _ (N.own ω S i) hq a)
  · intro j hj hn x hx
    have hu : j ∉ N.cut ω i := fun h => hn (Finset.mem_inter.mpr ⟨hj,h⟩)
    exact (N.outer_zone _ _ _ _).mpr
      ⟨(N.mem_footprint.mp hx).1,N.omitted_outside hu hx⟩

theorem far_separation (ν : Grid.Law) (r : ℕ) {ω : Sample} {k : Label}
    (i : ↥(N.patch ω k)) (hi : i.val ∉ N.cut ω k) {q : Fin n → ↥(N.patch ω k)}
    (hq : Grid.Included (N.row W ν r ω k (N.patch ω k) i) (N.depth k.1) n q) :
    N.Separated r ω (!k.1) k false (N.enlarged ω k) (N.patch ω k) q := by
  refine ⟨Finset.subset_insert _ _,N.complete_patch (N.cut_self ω k),?_,?_⟩
  · intro a
    exact N.outside_zone hi (N.included_position W ν r ω k _ i hq a)
  · intro j hj hn x hx
    have he := Finset.eq_of_mem_insert_of_notMem hj hn
    subst j
    exact (N.inner_zone _ _ _ _).mpr
      ⟨(N.mem_footprint.mp hx).1,N.footprint_self r ω k hx⟩

variable {N} {inner b : Bool} {q : Fin n → ↥T}

theorem Separated.tuple_support (h : N.Separated r ω b i inner S T q)
    (ν : Grid.Law) (k : Label) (t : ↥T) (a : Fin n → Posterior.Axis) :
    let U := N.row W ν r ω k T t
    DependsOn (Posterior.Cluster.tuple U.signal U.velocity q a)
      (N.zone r ω i inner : Set Site) := by
  intro U σ τ he
  funext u j
  have hp (x : Site) (hx : x ∈ N.footprint r ω (q u)) : σ x = τ x :=
    he x (h.measured u hx)
  have hu := N.row_support W ν r ω k T t (q u)
  exact Prod.ext (hu.1 j hp) (hu.2 (a u) j hp)

theorem Separated.extra_support (h : N.Separated r ω b i inner S T q)
    (ν : Grid.Law) (k : Label) (s : ↥S) (j : ↥S) (hj : j.val ∉ T) (a : Fin 2) :
    DependsOn ((N.row W ν r ω k S s).signal (j,a)) (N.zone r ω i (!inner) : Set Site) := by
  intro σ τ he
  exact (N.row_support W ν r ω k S s j).1 a fun x hx => he x (h.extra j j.property hj hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
