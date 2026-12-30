module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Result

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid

/-! Read the exact reciprocal mesh against a moving magnetic configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le)
open Read (Apart)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C ρ : ℝ}

/-- Apply the centred observation at the density of the physical mesh. -/
def Sequence.table (r : Sequence S Q) (d : Design) (j i : ℕ) : Table :=
  fun p q σ => (r.n i : ℝ)^3 * d.cell (r.b i) (r.n i) (fraction j) p q σ

theorem Sequence.table_continuous (r : Sequence S Q) (d : Design) (j i : ℕ) (p q : Fin 3) :
    Continuous (r.table d j i p q) :=
  (d.cell_local (r.b i) (r.lattice i) (fraction_pos j) (fraction_le j) p q).continuous.const_mul _

/-- At a fixed report spacing, moving outer lattice sites and arbitrary
subsequences give the same level as the shifted adjacent-net schedule. -/
theorem Sequence.level (r : Sequence S Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {j : ℕ} (hsize : 204 * ((1:ℝ)⁻¹ * fraction j) * d.trim j ≤ ρ)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Apart (2*ρ) y) (p q : Fin 3) :
    ∃ V, d.Level S Q 1 one_pos j l y p q V ∧
      ∀ (s : ℕ → ℕ) (w : ℕ → Fin m → Site), Tendsto s atTop atTop →
        Tendsto (fun k => position (mesh (r.n (s k))) ∘ w k) atTop (𝓝 y) →
        Tendsto (fun k => entry (r.b (s k)) (r.z (s k)) (r.table d j (s k) p q) l (w k))
          atTop (𝓝 V) := by
  let t := Design.size 1 one_pos j
  obtain ⟨V,hV⟩ := d.level_limit (t := t) hS hg hη hc hC (fraction_pos j) (fraction_le j)
    hρ hρ' hsize Q p q l hy
  refine ⟨V,?_,?_⟩
  · intro b a z w hr hw
    refine (hV ⟨b,zoomMesh 1 one_pos ∘ a,z,w,hr,hw⟩ (fun k => Design.level (a k) j) ?_).congr
      fun k => (d.entry_zoom (b k) (z k) (a k) (zoomMesh 1 one_pos (a k)) j p q l (w k)).symm
    refine ((Design.span_physical (Design.mesh_vanishing one_pos hr.fine) j).const_mul
      (1:ℝ)⁻¹).congr fun k => ?_
    change (1:ℝ)⁻¹ * ((a k).val * (Design.level (a k) j * fraction j)) =
      (1:ℝ)⁻¹ * (a k).val * (Design.level (a k) j * fraction j)
    ring
  intro s w hs hw
  let u : Read.Row S Q y := ⟨r.b ∘ s,(mesh ∘ r.n) ∘ s,r.z ∘ s,w,
    Infrared.Transit.Grid.subsequence r.real hs,hw⟩
  have hx : Tendsto (fun k => (u.a k).val * (r.n (s k) * fraction j)) atTop (𝓝 t.val) := by
    refine tendsto_const_nhds.congr fun k => ?_
    change (1:ℝ)⁻¹ * fraction j = (mesh (r.n (s k))).val * (r.n (s k) * fraction j)
    rw [mesh_val (r.lattice _),inv_one,one_mul,inv_mul_cancel_left₀
      (Nat.cast_ne_zero.mpr (r.lattice _).ne')]
  refine (hV u (r.n ∘ s) hx).congr fun k => ?_
  unfold table
  rw [Read.entry_smul]
  change ((mesh (r.n (s k))).val^3)⁻¹ * _ = _
  rw [mesh_val (r.lattice _),inv_pow,inv_inv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
