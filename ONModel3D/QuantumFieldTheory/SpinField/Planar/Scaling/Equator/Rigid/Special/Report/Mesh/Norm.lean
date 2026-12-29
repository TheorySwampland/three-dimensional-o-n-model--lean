module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Probe

/-! Transfer the uniform lattice bound at coincident roots to
the physical tensor. The estimate does not depend on the chosen
subsequence of magnetic unit conversions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Selection.Letter.Packet.Field.Radial
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {Q : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {a : Spacing} {c Δ M : ℝ}
    {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hr : Reconstructs (normalizedLaw Q) N J)
    (hd : Scales (normalizedLaw Q) Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))

include s hr hd

theorem tensor_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S z (Response.mesh (n i))) (normalizedLaw Q))
    (hc : Tendsto (fun i => conversion ν z (Response.mesh (n i)) ((n i:ℝ)*a.val))
      atTop (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (i j : Fin 3) :
    ‖tensor (normalizedLaw Q) (Limit.window W c) H k hk M Δ a 0 i j‖ ≤
      Grid.entryPrice W k 2 * a.val⁻¹ ^ 3 * M^24 := by
  have hz : Tendsto (fun u => position (Response.mesh (n u)) 0) atTop (𝓝 0) := by
    have h (b : Spacing) : position b 0 = 0 := by ext; simp [position]
    simp only [h]
    exact tendsto_const_nhds
  have ht := cross_limit s hr hd W H k hk hν hS hn hl hc hg hM j i i
    (v := fun _ => 0) hz
  dsimp only at ht
  rw [Interior.shift_zero,real_inner_self_eq_norm_sq] at ht
  have hp := Grid.entryPrice_pos W hg 2
  have ha := a.property
  have hm₀ := zero_lt_one.trans_le hM
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hp.le
    (pow_nonneg (inv_pos.mpr ha).le 3)) (pow_nonneg hm₀.le 24))
  apply le_of_tendsto ht
  have hℓ := (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property
  filter_upwards [hℓ.eventually_ge_atTop 4,hn.eventually (eventually_gt_atTop 0)] with u hu hu'
  have hv : 4 ≤ (n u:ℝ)*a.val := hu
  have hm := ((Selection.Observation.Estimate.Discrete.Change.net_translates
    hν W H hg hv hM).original i j).moment ν (Or.inl rfl)
  have he (σ : SpinConfiguration 2) : (fun x => σ (0+x)) = σ := by simp
  simp only [Pair.cross,he,← sq]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (n u:ℝ)^6)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
