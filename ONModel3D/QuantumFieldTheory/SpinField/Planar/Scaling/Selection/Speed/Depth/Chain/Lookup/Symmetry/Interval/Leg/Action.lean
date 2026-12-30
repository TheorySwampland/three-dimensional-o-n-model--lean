module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry

/-! A marker and its radial reading both transform as a signed
internal vector. The centered one-leg states have this same action
before choosing a stationary letter system. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical hiding halfTurn
open Reference MeasureTheory Stress Filter
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (action moved action_vector action_flow Internal)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fusion.Odd
open UniqueCFT.Report (Law)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {φ : Group3 →* Equiv.Perm A} {W : Reader (A × Tag.Bits)}

theorem Cell.marker_transform (h : Cell (bits φ) W) (g : Group3) (i : Fin 2) (ω : Field 2) :
    marker W i (Meet.Restart.Tagged.Omit.transform g ω) = g.2.sign i * marker W (g.2.perm i) ω := by
  unfold marker Law.mean
  rw [← ((bits φ) g).symm.sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := h.covariant g ω 0 b
  rw [Meet.Restart.Tagged.Omit.site_zero,Letter.Packet.Field.origin,
    Letter.Packet.Field.origin] at he
  rw [he,show Tag.mark i (((bits φ) g).symm b) = g.2.sign i * Tag.mark (g.2.perm i) b from
    Recovery.Letter.Restart.Symmetry.mark (φ g) g.2 i b,mul_left_comm]

theorem Cell.action (h : Cell (bits φ) W) (s : System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (g : Group3) (i : Fin 2) :
    action s ho g (read s (vector Q W i)) = g.2.sign i • read s (vector Q W (g.2.perm i)) := by
  let H := h.local_marker i
  have he : ((H.transform g).vector s).val = g.2.sign i • vector Q W (g.2.perm i) := by
    apply Lp.ext
    refine ((H.transform g).represents s).trans (Filter.EventuallyEq.symm ?_)
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [vector_ae Q W (g.2.perm i)] with ω hω
    rw [Pi.smul_apply,hω,smul_eq_mul]
    exact (h.marker_transform g i ω).symm
  rw [local_read s H,← H.read_transform s ho g]
  exact (read_local s ((H.transform g).vector s)).symm.trans (by rw [he,map_smul])

theorem action_state (s : System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (u : Internal) (i : Fin 2) :
    action s ho (1,u) (Magnet.state (normalizedKernel Q) Δ i) =
      u.sign i • Magnet.state (normalizedKernel Q) Δ (u.perm i) := by
  let T := action s ho (1,u)
  have hw : moved (1,u) (Magnet.leg i) = Magnet.leg (u.perm i) := by
    rw [moved,show ((1,u) : Group3).1 = 1 from rfl,map_one,
      Uniqueness.Rank.Radial.Cube.word_one]
    rfl
  have hb : T (Magnet.base (normalizedKernel Q) Δ i) =
      u.sign i • Magnet.base (normalizedKernel Q) Δ (u.perm i) := by
    dsimp only [T,Magnet.base]
    rw [action_vector,hw]
    change (∏ _ : Fin 1, u.sign i) • _ = _
    rw [Fin.prod_univ_one]
  refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (s.geometry.limit i))
    (((s.geometry.limit (u.perm i)).const_smul (u.sign i)).congr' ?_)
  filter_upwards [Layer.eventually_unit] with t ht
  change u.sign i • Magnet.approach (normalizedKernel Q) Δ (u.perm i) t =
    T (Magnet.approach (normalizedKernel Q) Δ i t)
  simp only [Magnet.approach,Layer.normalized,smul_apply,map_smul]
  rw [show T (Stress.Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ t
    (Magnet.base (normalizedKernel Q) Δ i)) =
    Stress.Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ t
      (T (Magnet.base (normalizedKernel Q) Δ i)) from action_flow s ho ht _ _,
    hb,map_smul,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
