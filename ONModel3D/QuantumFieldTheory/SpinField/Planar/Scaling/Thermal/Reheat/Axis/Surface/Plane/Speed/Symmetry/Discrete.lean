module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Isometry.Discrete
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

/-! Spatial involutions preserve finite digit supports and the full
discrete preparation core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open Ultra UniqueCFT.Entropy
open Equator.Plane (Bit block data)
open Equator.Plane.Bridge (Row hit row_weight measurable_hit)
open Light.Plane (atom atom_ae)
open scoped Matrix.Norms.L2Operator

variable (f : Flip)

theorem digit_invariant (β : Band) : CylinderInvariant (data (XY.freeState β)) f.bit := by
  intro s x
  rw [← cylinder_relabel, row_weight, row_weight, f.hit_flip]
  simp only [measureReal_def]
  rw [(preserving f β).measure_preimage (measurable_hit x).nullMeasurableSet]

theorem atom_map (β : Band) {s : Finset Bit} (x : Row s) :
    unitary f β (atom (XY.freeState β) x) = atom (XY.freeState β) (relabel f.bit s x) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := preserving f β
  filter_upwards [unitary_ae f β (atom (XY.freeState β) x), hp.quasiMeasurePreserving.ae_eq_comp (atom_ae (XY.freeState β) x),
    atom_ae (XY.freeState β) (relabel f.bit s x)] with σ h₁ h₂ h₃
  rw [h₁, h₃]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂, f.hit_flip]
  rfl

private theorem fixed_of_block (β : Band) {B : Finset Sweep.Site}
    {n : ℕ} {s : Finset Bit} (h : block n B = s) (M : Matrix (Row s) (Row s) ℂ)
    {K : ℝ} (hm : ‖M‖ ≤ K) :
    Edge.Fixed β B K (Edge.digit β s M) := by
  subst s
  exact ⟨n, M, hm, rfl⟩

theorem fixed_digit (β : Band) {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole β →L[ℂ] Whole β} (hT : Edge.Fixed β B K T) :
    Edge.Fixed β (B.map f.site.toEmbedding) K
      ((↑(unitary f β) : Whole β →L[ℂ] Whole β) * T *
        (↑(unitary f β) : Whole β →L[ℂ] Whole β)) := by
  obtain ⟨n, M, hM, rfl⟩ := hT
  have hs : (unitary f β).symm = unitary f β := by
    apply LinearIsometryEquiv.ext
    intro x
    apply (unitary f β).injective
    exact ((unitary f β).apply_symm_apply x).trans (twice f β x).symm
  have he := digit_relabel β f.bit (digit_invariant f β) (unitary f β)
    (fun x => atom_map f β x) M
  rw [hs] at he
  rw [he]
  apply fixed_of_block β (f.block_map n B)
  rwa [Equator.Contact.Outer.Multiply.norm_reindex]

variable (b : ℕ → Band)

def reading (T : operators (family b)) : operators (family b) :=
  ⟨fun i => (rows f b).val i * T.val i * (rows f b).val i, by
    obtain ⟨K, hK⟩ := T.property
    refine ⟨K, fun i => ?_⟩
    let A := (rows f b).val i
    have hA : ‖A‖ ≤ 1 := row_bound f (b i)
    exact (norm_mul_le (A * T.val i) A).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hA).trans
        ((norm_mul_le A (T.val i)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (hK i))))⟩

theorem reading_finite {t : ℕ → ℝ} {T : operators (family b)} (hT : FiniteReading b t T) :
    FiniteReading b t (reading f b T) := by
  obtain ⟨R, K, hR, hK, hs⟩ := hT
  refine ⟨R, K, hR, hK, fun i => ?_⟩
  obtain ⟨B, hB, hfixed⟩ := hs i
  refine ⟨B.map f.site.toEmbedding, ?_, fixed_digit f (b i) hfixed⟩
  intro x hx j
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact f.site_bound y (hB y hy) j

private theorem ride_insert (T : operators (family b)) (ξ : sections (family b)) :
    ride f b (act T ξ) = act (reading f b T) (ride f b ξ) := by
  apply Subtype.ext
  funext i
  change unitary f (b i) (T.val i (ξ.val i)) =
    unitary f (b i) (T.val i (unitary f (b i) (unitary f (b i) (ξ.val i))))
  rw [twice]

theorem ride_discrete {t : ℕ → ℝ} {ξ : sections (family b)} (hξ : Discrete b t ξ) :
    Discrete b t (ride f b ξ) := by
  induction hξ with
  | vacuum =>
    rw [ride_vacuum]
    exact .vacuum
  | delay _ hs ih =>
    rw [ride_heat]
    exact .delay ih hs
  | insert _ hs hT ih =>
    rw [ride_heat, ride_insert]
    exact .insert ih hs (reading_finite f b hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
