module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Change

/-! Combining independent digit registers is a relabelling.
The coordinate projection on a union is the product of the two
projections, before or after a commuting operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Strong
open Equator.Loop.Time.Light
open Equator.Prior (flat)
open Equator.Prior.Volume (flat_disjoint cell Config volume measure_split measurable_slot slot_congr)
open Equator.Plane (layer block block_mono block_union block_disjoint)
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {hz : Z ⊆ layer n}
    {ha : A ⊆ layer n} {hb : B ⊆ layer n}

def splitAt (k : ℕ) (h : Disjoint Z A) :
    Register k (Z ∪ A) ≃ Register k Z × Register k A :=
  UniqueCFT.Entropy.split (block_disjoint k h) (block_union k Z A).symm

def together (h : Disjoint Z A) (z : Register k Z) (i : Register k A) : Register k (Z ∪ A) :=
  (splitAt k h).symm (z,i)

theorem together_cell (h : Disjoint Z A) (σ : Config) :
    together h (cell k Z σ) (cell k A σ) = cell k (Z ∪ A) σ :=
  (splitAt k h).symm_apply_apply (cell k (Z ∪ A) σ)

theorem together_slot (h : Disjoint Z A) (z : Register k Z) (i : Register k A) :
    cell k (Z ∪ A) ⁻¹' {together h z i} = cell k Z ⁻¹' {z} ∩ cell k A ⁻¹' {i} := by
  ext σ
  change cell k (Z ∪ A) σ = (splitAt k h).symm (z,i) ↔ _
  rw [Equiv.eq_symm_apply]
  change (cell k Z σ,cell k A σ) = (z,i) ↔ cell k Z σ = z ∧ cell k A σ = i
  rw [Prod.mk.injEq]

theorem together_volume (h : Disjoint Z A) (z : Register k Z) (i : Register k A) :
    volume k (Z ∪ A) (together h z i) = volume k Z z * volume k A i := by
  rw [volume,together_slot]
  exact measure_split (measurable_slot ..) (measurable_slot ..) (flat Z)
    (fun _ _ => slot_congr) fun _ _ he =>
      slot_congr fun x hx => he x (Finset.disjoint_right.mp (flat_disjoint h) hx)

theorem together_sum (h : Disjoint Z A) (f : Register k (Z ∪ A) → ℝ) :
    ∑ z, ∑ i, f (together h z i) = ∑ p, f p := by
  rw [← (splitAt k h).symm.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem together_port (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (h : Disjoint Z A)
    (z : Register k Z) (i : Register k A) (x : Space n k) :
    port k (Finset.union_subset hz ha) (together h z i) x = port k ha i (port k hz z x) := by
  ext q
  simp only [port,recordProjection.apply,together,Equiv.eq_symm_apply]
  have he : splitAt k h (Wave.restrictBits (block_mono (le_refl k) (Finset.union_subset hz ha)) q) =
      (Wave.restrictBits (block_mono (le_refl k) hz) q,
       Wave.restrictBits (block_mono (le_refl k) ha) q) := rfl
  simp only [he,Prod.mk.injEq]
  split_ifs <;> grind

theorem ports (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B)
    (i : Register k A) (j : Register k B) : port k ha i * port k hb j = port k hb j * port k ha i :=
  VonNeumannAlgebra.mem_commutant_iff.mp
    ((part_apart (k := k) (ha := hb) (hb := ha) hd.symm) (port_mem hb j)) _ (port_mem ha i)

def rows (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B) (x : Space n k) :
    Rows (Space n k) (Register k A) (Register k B) where
  base := x
  left i := port k ha i x
  right j := port k hb j x
  both i j := port k hb j (port k ha i x)
  first := port_sq ha x
  second := port_sq hb x
  row i := port_sq hb (port k ha i x)
  col j := by
    have he (i : Register k A) : port k hb j (port k ha i x) = port k ha i (port k hb j x) := by
      rw [← mul_apply_eq_comp,← ports ha hb hd,mul_apply_eq_comp]
    simp only [he]
    exact port_sq ha _

variable {Y : Space n k →L[ℂ] Space n k}

theorem rows_under (hd : Disjoint A B) (hY : ‖Y‖ ≤ 1)
    (hA : Y ∈ (part k ha).commutant) (hB : Y ∈ (part k hb).commutant) (x : Space n k) :
    (rows ha hb hd (Y x)).Under (rows ha hb hd x) := by
  intro i j
  change ‖port k hb j (port k ha i (Y x))‖^2 ≤ ‖port k hb j (port k ha i x)‖^2
  rw [port_apply hA,port_apply hB]
  exact smaller hY _

theorem rows_port (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B)
    (hz : Z ⊆ layer n) (hl : Disjoint Z A) (hr : Disjoint Z B)
    (z : Register k Z) (i : Register k A) (j : Register k B) :
    (rows ha hb hd (port k hz z (vacuum n k))).point i j =
      Real.log (prob n (together (Finset.disjoint_union_left.mpr ⟨hr,hd⟩) (together hl z i) j)) +
      Real.log (prob n z) - Real.log (prob n (together hl z i)) - Real.log (prob n (together hr z j)) := by
  rw [← port_prob (Finset.union_subset (Finset.union_subset hz ha) hb),← port_prob hz,
    ← port_prob (Finset.union_subset hz ha),← port_prob (Finset.union_subset hz hb),
    together_port (Finset.union_subset hz ha) hb,together_port hz ha,together_port hz hb]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
