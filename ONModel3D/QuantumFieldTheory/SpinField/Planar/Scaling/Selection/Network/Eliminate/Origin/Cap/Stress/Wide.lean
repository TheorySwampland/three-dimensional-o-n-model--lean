module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The tensor of a small width at a conformal cluster law. Its pairing
with a stream and separate windows is read by its radial vector, and the
part of energy above three is negligible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical hiding rotate
open NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Reconstructs Scales OrthogonalLaw)
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension Tensor strain)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial (Band UnitRadius flow)
open Stress.Insertion.Radial.Mirror (GapAbove)
open Equator.Rigid (normalizedKernel normalizedLaw line axialUnit axialUnit_ratio)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    {Δ M : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}

/-- In the axial unit the conversion of the report network has a limit
along every sequence of meshes. -/
theorem conversion_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hu : 0 < line Q 1) (Δ : ℝ) (a : Spacing) : ∃ c : ℝ,
      Tendsto (fun i => Report.Mesh.conversion ν (axialUnit hν) (mesh (n i)) ((n i:ℝ)*a.val)) atTop
        (𝓝 (c * a.val^(Δ-3))) := by
  have hv : Vanishing fun i => mesh (n i) := Response.mesh_vanishing.comp hn
  have h₁ := (Pair.Physical.conversion hν hS hp hn hl a.property).2
  have h₂ := axialUnit_ratio hν hS hp hv hl hu
  have h₃ := h₁.div h₂ (inv_pos.mpr (Real.sqrt_pos.mpr hu)).ne'
  let L := (Real.sqrt (a.val^3 * Pair.Physical.mass Q a.val))⁻¹ / (Real.sqrt (line Q 1))⁻¹
  refine ⟨L / a.val^(Δ-3),?_⟩
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos a.property _).ne']
  refine h₃.congr fun i => ?_
  have hz₁ := (probeUnit ν S p (mesh (n i))).property
  have hz₂ := (axialUnit hν (mesh (n i))).property
  have he := (mesh (n i)).property
  rw [Pi.div_apply,Report.Mesh.conversion,Report.Mesh.conversion]
  have h₁ : (probeUnit ν S p (mesh (n i))).val ≠ 0 := hz₁.ne'
  have h₂ : (axialUnit hν (mesh (n i))).val ≠ 0 := hz₂.ne'
  have h₃ : (mesh (n i)).val ≠ 0 := he.ne'
  field_simp

/-- The axial unit is comparable to the unit of the report network. -/
theorem unit_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hu : 0 < line Q 1) : ∃ C : ℝ, ∀ᶠ i in atTop, (axialUnit hν (mesh (n i))).val ≤
      C * (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (n i))).val := by
  have hv : Vanishing fun i => mesh (n i) := Response.mesh_vanishing.comp hn
  obtain ⟨L,_,hL,_,hc⟩ := probe_comparable hν hS hp
  have ht := Ratio.tendsto_atBot_of_vanishing hv
  have h₂ := axialUnit_ratio hν hS hp hv hl hu
  let R := (Real.sqrt (line Q 1))⁻¹ + 1
  have hR : 0 < R := by positivity
  refine ⟨R * L⁻¹,?_⟩
  filter_upwards [ht.eventually hc,ht.eventually (probe_pos hν hS hp),
    h₂.eventually_le_const (lt_add_one _)] with i h₁ h₃ h₄
  have hz := (probeUnit ν S p (mesh (n i))).property
  rw [div_le_iff₀ hz] at h₄
  have h₅ : (probeUnit ν S p (mesh (n i))).val * L ≤
      (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (n i))).val := by
    simp only [probeUnit,dite_eq_left h₃]
    rw [inv_mul_le_iff₀ h₃,mul_comm]
    exact h₁.1
  refine h₄.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  rwa [← div_eq_inv_mul,le_div_iff₀ hL]

variable (s : System Q Δ) (hr : Reconstructs (normalizedLaw Q) N J)
    (ho : OrthogonalLaw (normalizedLaw Q)) (hd : Scales (normalizedLaw Q) Δ)

theorem clear_of_room {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential} {r D : ℝ}
    (hf : Steady f v P) (h : Room f v P r D) (l : Fin m → Fin 2) {b : Spacing} (hb : b.val ≤ r) :
    Clear (Block.mk m l f) P b := by
  refine ⟨Selection.Observation.Estimate.Discrete.Common.Stokes.velocity_compact hf.stream,
    fun x i j hx => ⟨hf.compact,hf.apart,fun k y hy => ?_⟩⟩
  by_contra hn
  refine hx (strain_flat (h.flat k y hy x ?_) i j)
  have h₁ := Current.Multiple.norm_le_radius (y - x)
  rw [norm_sub_rev] at h₁
  linarith only [h₁,not_lt.mp hn,hb,h.radius]

include hr hd in
/-- The pairing with the tensor of a fixed width is read by its radial vector. -/
theorem tensor_work (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (a : Spacing) {b : Block} {P : Potential} {r : Spacing} (h : Clear b P r)
    (hl : 203*a.val*M ≤ r.val) :
    work P (fun x i j => ∫ ω, Report.tensor (normalizedLaw Q) W H k hk M Δ a x i j ω *
      product₀ b.l b.f ω ∂(normalizedLaw Q).toMeasure) =
      load Q Δ b P r (r.val^3 • fun i j =>
        Interior.read s r (Report.tensor (normalizedLaw Q) W H k hk M Δ a 0 i j)) := by
  have hloc (i j : Fin 3) : Report.tensor (normalizedLaw Q) W H k hk M Δ a 0 i j ∈ interior Q 0 r :=
    localSpace_mono _ _ hl ((Report.field W H k hk a 0 hM s.regular hr hd).1 i j)
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  by_cases hx : strain (velocity P) x i j = 0
  · rw [hx,zero_mul,zero_mul]
  refine congrArg (_ * ·) ?_
  have h₀ := h.around x i j hx
  rw [Pi.smul_apply,Pi.smul_apply,Interior.read_ball s r ⟨_,hloc i j⟩,reading_eq s h₀,
    real_inner_smul_left,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 r.property.ne'),one_mul,
    ← shift_inner s h₀ ⟨_,hloc i j⟩]
  change _ = ⟪Interior.shift s x (Report.tensor (normalizedLaw Q) W H k hk M Δ a 0 i j),_⟫
  rw [Report.move s hr hd W H k hk hM a x i j,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [product_ae s.regular.products b.tests] with ω hω
  rw [Real.inner_apply]
  exact congrArg (_ * ·) hω.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
