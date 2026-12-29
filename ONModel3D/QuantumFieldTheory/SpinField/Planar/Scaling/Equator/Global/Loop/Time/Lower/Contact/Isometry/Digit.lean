module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

/-! Spatial flips carry fixed digit readings to their flipped lattice supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block data digit mem_block word)
open Equator.Plane.Bridge (Row hit row_weight measurable_hit)
open Light.Plane (Whole atom atom_ae)
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (f : Flip)

def bit : Equiv.Perm Bit := f.site.prodCongr (Equiv.refl ℕ)

theorem block_map (n : ℕ) (B : Finset Sweep.Site) :
    block n (B.map f.site.toEmbedding) = (block n B).map f.bit.toEmbedding := by
  ext i
  rw [mem_block, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hj, he⟩, hi⟩
    exact ⟨(j, i.2), mem_block.mpr ⟨hj, hi⟩, Prod.ext he rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.1, (mem_block.mp hj).1, rfl⟩, (mem_block.mp hj).2⟩

private theorem word_flip :
    (fun ω : Bit → Bool => ω ∘ f.bit) ∘ word = word ∘ (fun σ => σ ∘ f.lattice) := by
  funext σ i
  change digit i.2 (σ (Equator.Plane.place (f.site i.1))) =
    digit i.2 (σ (f.lattice (Equator.Plane.place i.1)))
  rw [f.place]

private theorem hit_flip {s : Finset Bit} (x : Row s) :
    hit (relabel f.bit s x) = (fun σ => σ ∘ f.lattice) ⁻¹' hit x := by
  unfold hit
  rw [cylinder_relabel, ← Set.preimage_comp, f.word_flip, Set.preimage_comp]

theorem digit_invariant (hν : IsFreeBoundaryState betaChi ν) : CylinderInvariant (data ν) f.bit := by
  intro s x
  rw [← cylinder_relabel, row_weight, row_weight, f.hit_flip]
  simp only [measureReal_def]
  rw [(f.preserving hν).measure_preimage (measurable_hit x).nullMeasurableSet]

theorem atom_map (hν : IsFreeBoundaryState betaChi ν) {s : Finset Bit} (x : Row s) :
    f.unitary hν (atom ν x) = atom ν (relabel f.bit s x) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := f.preserving hν
  filter_upwards [f.unitary_ae hν (atom ν x), hp.quasiMeasurePreserving.ae_eq_comp (atom_ae ν x),
    atom_ae ν (relabel f.bit s x)] with σ h₁ h₂ h₃
  rw [h₁, h₃]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂, f.hit_flip]
  rfl

private theorem fixed_of_block (hν : IsFreeBoundaryState betaChi ν) {B : Finset Sweep.Site}
    {n : ℕ} {s : Finset Bit} (h : block n B = s) (M : Matrix (Row s) (Row s) ℂ)
    {K : ℝ} (hm : ‖M‖ ≤ K) :
    Light.Edge.Fixed hν B K (Light.Edge.digit hν s M) := by
  subst s
  exact ⟨n, M, hm, rfl⟩

theorem fixed_digit (hν : IsFreeBoundaryState betaChi ν) {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole ν →L[ℂ] Whole ν} (hT : Light.Edge.Fixed hν B K T) :
    Light.Edge.Fixed hν (B.map f.site.toEmbedding) K
      ((↑(f.unitary hν) : Whole ν →L[ℂ] Whole ν) * T *
        (↑(f.unitary hν) : Whole ν →L[ℂ] Whole ν)) := by
  obtain ⟨n, M, hM, rfl⟩ := hT
  have hs : (f.unitary hν).symm = f.unitary hν := by
    apply LinearIsometryEquiv.ext
    intro x
    apply (f.unitary hν).injective
    exact ((f.unitary hν).apply_symm_apply x).trans (f.twice hν x).symm
  have he := Symmetry.digit_relabel hν f.bit (f.digit_invariant hν) (f.unitary hν)
    (fun x => f.atom_map hν x) M
  rw [hs] at he
  rw [he]
  apply fixed_of_block hν (f.block_map n B)
  rwa [Equator.Contact.Outer.Multiply.norm_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
