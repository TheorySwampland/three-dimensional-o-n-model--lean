module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Root.Virtual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Region

/-! One observation mesh embedded in a plan with two equal spacings.
Relabeling posterior laws and Gaussian noises does not change the
variation of the spin endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics.FixedCenter.Five
open Posterior

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J]

def relabel (e : I ≃ J) : Sample J ≃ᵐ Sample I where
  toFun := restrict e.toEmbedding
  invFun := restrict e.symm.toEmbedding
  left_inv := by
    rintro ⟨σ, ξ⟩
    change (σ, noise e.symm.toEmbedding (noise e.toEmbedding ξ)) = (σ,ξ)
    exact Prod.ext rfl (funext fun u => by simp [noise])
  right_inv := by
    rintro ⟨σ, ξ⟩
    change (σ, noise e.toEmbedding (noise e.symm.toEmbedding ξ)) = (σ,ξ)
    exact Prod.ext rfl (funext fun u => by simp [noise])
  measurable_toFun := measurable_fst.prodMk ((preserving_noise e.toEmbedding).measurable.comp
    measurable_snd)
  measurable_invFun := measurable_fst.prodMk ((preserving_noise e.symm.toEmbedding).measurable.comp
    measurable_snd)

theorem preserving_relabel (ν : Grid.Law) (e : I ≃ J) :
    MeasurePreserving (relabel e) (ν.toMeasure.prod (Grid.noise J))
      (ν.toMeasure.prod (Grid.noise I)) := preserving_restrict ν e.toEmbedding

variable {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}

theorem pdf_relabel (e : I ≃ J) (h : ∀ i a, S (i,a) = T (e i,a))
    (z : Sample J) (σ : SpinConfiguration 2) :
    Heat.pdf 1 (table S σ) (output S (relabel e z)) =
      Heat.pdf 1 (table T σ) (output T z) := by
  unfold Heat.pdf
  rw [← (Equiv.prodCongr e (Equiv.refl (Fin 2))).prod_comp]
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,a⟩ _
  simp only [table, output, h]
  rfl

theorem post_relabel (ν : Grid.Law) (e : I ≃ J) (h : ∀ i a, S (i,a) = T (e i,a))
    (z : Sample J) :
    Heat.post ν.toMeasure (table S) 1 (output S (relabel e z)) =
      Heat.post ν.toMeasure (table T) 1 (output T z) := by
  unfold Heat.post Heat.density
  simp_rw [pdf_relabel e h]

theorem tv_relabel (ν : Grid.Law) (e : I ≃ J) (h : ∀ i a, S (i,a) = T (e i,a))
    (A B : Finset Site) :
    Height.Endpoint.tv ν S A B = Height.Endpoint.tv ν T A B := by
  unfold Height.Endpoint.tv
  rw [← (preserving_relabel ν e).integral_comp' (fun z =>
    Height.Endpoint.gap (Heat.post ν.toMeasure (table S) 1 (output S z)) A B)]
  exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [post_relabel ν e h z])

end Trim

namespace Nets

open StatisticalMechanics.PhaseDiagram

variable (N : Nets) (b : Bool) {L R : ℝ}

/-- Both colors use the spacing of the selected single mesh. -/
def equalMesh (hL : 1 ≤ L) : Nets where
  k := N.k
  hk := N.hk
  D := N.D
  length _ := N.length b
  wide _ := N.wide b
  width := N.length b * L
  covers _ := le_mul_of_one_le_right (N.length_pos b).le hL

theorem equalMesh_depth (hL : 1 ≤ L) (a : Bool) : (N.equalMesh b hL).depth a = L := by
  change N.length b * L / N.length b = L
  rw [mul_div_cancel_left₀ _ (N.length_pos b).ne']

theorem equalMesh_reach (hL : 1 ≤ L) (h : L ≤ N.depth b) :
    (N.equalMesh b hL).reach ≤ N.reach := by
  rw [← (N.equalMesh b hL).reach_eq b, N.equalMesh_depth]
  exact N.reach_le b h

theorem equalMesh_same (hL : 1 ≤ L) (a : Bool) (x : Point 2) (g : SpinGroup 3) :
    (N.equalMesh b hL).virtual b x g = (N.equalMesh b hL).virtual a x g := rfl

theorem equalMesh_anchor (hL : 1 ≤ L) (x : Point 2) (g : SpinGroup 3) :
    let P := N.equalMesh b hL
    P.anchor (P.virtual b x g) (!b,0) = 0 := by
  dsimp only
  rw [N.equalMesh_same b hL (!b)]
  exact (N.equalMesh b hL).virtual_anchor (!b) x g

theorem equalMesh_center (hL : 1 ≤ L) (x : Point 2) (g : SpinGroup 3) :
    let P := N.equalMesh b hL
    (b,0) ∈ P.cut (P.virtual b x g) (!b,0) := by
  let P := N.equalMesh b hL
  change (b,0) ∈ P.cut (P.virtual b x g) (!b,0)
  have hu : P.point (P.virtual b x g) (!b,0) = offset x := by
    change P.point (P.virtual (!b) x g) (!b,0) = _
    exact P.virtual_origin (!b) x g
  rw [P.mem_cut, hu, P.virtual_origin, sub_self, show radius (0 : Point 2) = 0 by simp [radius]]
  linarith [P.width_four]

theorem equalMesh_complete (hL : 1 ≤ L) (hR : L ≤ R) (ω : Sample) :
    let P := N.equalMesh b hL
    P.Complete ω b (b,0) (P.slice b R) := by
  rintro Q ⟨a,j⟩ hj ha
  change a = b at ha
  subst a
  have hm := Q.localTag_mem ω (b,0) j
  rw [show localTag (b,0) j = (b,j) from Prod.ext rfl (zero_add j)] at hm
  have he : Q.depth ((b, (0 : Site))).1 = L := N.equalMesh_depth b hL _
  rw [he] at hm
  exact Finset.mem_map.mpr ⟨j, Grid.Net.cells_mono _ hR (hm.mp hj), rfl⟩

theorem equalMesh_enlarged (hL : 1 ≤ L) (hR : L ≤ R) (hcap : R ≤ 5 * L)
    (x : Point 2) (g : SpinGroup 3) :
    let P := N.equalMesh b hL
    P.slice b R ⊆ P.enlarged (P.virtual b x g) (!b,0) := by
  intro P j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  apply Finset.mem_insert_of_mem
  refine P.mem_patch.mpr ⟨?_, Or.inl (Bool.not_ne_self b).symm⟩
  have hu : P.point (P.virtual b x g) (!b,0) = offset x := by
    change P.point (P.virtual (!b) x g) (!b,0) = _
    exact P.virtual_origin (!b) x g
  rw [P.larger_mem, hu]
  change radius (P.point (P.virtual b x g) (b,i) - offset x) ≤ _
  rw [P.virtual_point, Grid.Net.center, add_sub_cancel_left, Geometry.radius_smul
    (P.length_pos b).le]
  have hbound := (Grid.Net.radial (by linarith [P.hk] : 1 ≤ (P.k : ℝ)) (hL.trans hR) i g).mp hi
  refine (mul_le_mul_of_nonneg_left (hbound.trans
    (by linarith : 100 * R ≤ 500 * L)) (P.length_pos b).le).trans_eq ?_
  change N.length b * (500 * L) = 500 * (N.length b * L)
  ring

end Nets

namespace Nets

open StatisticalMechanics.PhaseDiagram

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {b : Bool} {L R δ E : ℝ}

theorem equalMesh_comparable (b : Bool) (hL : 1 ≤ L) :
    (N.equalMesh b hL).Comparable := by
  intro x y
  exact le_mul_of_one_le_left (N.length_pos b).le one_le_two

theorem singleBand_subset (b : Bool) (hL : 1 ≤ L) (x : Point 2)
    (g : SpinGroup 3) (δ : ℝ) (inner : Bool) :
    let P := N.equalMesh b hL
    N.singleBand b L δ inner ⊆ P.band (6 * N.reach) (P.virtual b x g) (b,0) δ inner := by
  intro P u hu
  simp only [singleBand, Finset.mem_filter] at hu
  simp only [band, Finset.mem_filter]
  refine ⟨Cut.box_subset (by omega) hu.1, ?_⟩
  have hw : P.width = N.length b * L := rfl
  cases inner <;> simpa [region, P.virtual_anchor, hw] using hu.2

theorem annularTV_eq (ν : Grid.Law) (hL : 1 ≤ L) (hR : L ≤ R) (h : R ≤ N.depth b)
    (x : Point 2) (g : SpinGroup 3) (δ : ℝ) :
    let P := N.equalMesh b hL
    N.annularTV W ν b L R δ x g = P.meanTV W ν (6 * N.reach)
      (P.virtual b x g) (!b,0) (P.slice b R)
      (N.singleBand b L δ true) (N.singleBand b L δ false) := by
  intro P
  have hh : Grid.Net.reach (P.length b) R ≤ 6 * N.reach :=
    (N.reach_le b h).trans (by omega)
  unfold annularTV meanTV
  refine integral_congr_ae (.of_forall fun η => Trim.tv_relabel ν (P.index b R) ?_ _ _)
  intro i a
  simp only [Bool.not_not]
  exact P.fixed_signal_of_le W ν b x g (hL.trans hR) hh η i a

theorem annularTV_le (hL : 1 ≤ L) (hR : L ≤ R) (hr : R ≤ N.depth b)
    (hcap : R ≤ 5 * L) (hδ : δ ∈ Set.Icc (1 / 65536) 1)
    (x : Point 2) (g : SpinGroup 3)
    (hs : let P := N.equalMesh b hL
      P.SectorTV W ν (6 * N.reach) (P.virtual b x g) (!b,0) E) :
    N.annularTV W ν b L R δ x g ≤ E := by
  rw [N.annularTV_eq W ν hL hR hr]
  let P := N.equalMesh b hL
  have hc : P.Complete (P.virtual b x g) (!(!b)) (b,0) (P.slice b R) := by
    rw [Bool.not_not]
    exact N.equalMesh_complete b hL hR _
  exact hs _ (N.equalMesh_center b hL x g) _ (N.equalMesh_enlarged b hL hR hcap x g)
    hc δ hδ _ _ (N.singleBand_subset b hL x g δ true)
    (N.singleBand_subset b hL x g δ false)

theorem singleTV_of_sector (hL : 65536 ≤ L) (hle : L ≤ N.depth b)
    (hR : N.depth b ≤ 5 * L)
    (hs : let P := N.equalMesh b ((by norm_num : (1 : ℝ) ≤ 65536).trans hL)
      ∀ x g, P.SectorTV W ν (6 * N.reach) (P.virtual b x g) (!b,0) E) :
    N.SingleTV W ν b L E := by
  have h₁ : 1 ≤ L := by linarith
  intro x g
  refine ⟨N.annularTV_le W h₁ le_rfl hle (by linarith)
    (by norm_num [Set.mem_Icc]) x g (hs x g), ?_⟩
  intro δ hδ
  refine N.annularTV_le W h₁ hle le_rfl hR ?_ x g (hs x g)
  rcases hδ with rfl | rfl <;> norm_num [Set.mem_Icc]

end Nets


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
