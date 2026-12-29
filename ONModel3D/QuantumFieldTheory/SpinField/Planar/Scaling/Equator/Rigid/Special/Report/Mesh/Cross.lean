module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Expand

/-! Read the physical cross moment at the reciprocal mesh.
The translated entry acts on the same field realization. -/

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

open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

private theorem base (ν : Grid.Law) (V : Selection.Observation.Estimate.Discrete.Raw)
    (v : Site) (i j l : Fin 3) :
    (∫ σ, V (shiftSpin 0 σ) i j * V (shiftSpin v σ) l j ∂ν.toMeasure) =
      Pair.cross ν V j i l v := by
  have he (σ : SpinConfiguration 2) : shiftSpin 0 σ = σ := by
    funext y
    change σ (0 + y) = σ y
    rw [zero_add]
  simp_rw [he]
  rfl

include hr hd

theorem cross_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hn : Tendsto n atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S z (Response.mesh (n i))) (normalizedLaw Q))
    (hc : Tendsto (fun i => conversion ν z (Response.mesh (n i)) ((n i:ℝ)*a.val))
      atTop (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) (j i l : Fin 3)
    {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun u => position (Response.mesh (n u)) (v u)) atTop (𝓝 x)) :

    let X := tensor (normalizedLaw Q) (Limit.window W c) H k hk M Δ a 0
    let V := fun u => Grid.Net.reading W ν H k ((n u:ℝ)*a.val) M
    Tendsto (fun u => (n u:ℝ)^6 * Pair.cross ν (V u) j i l (v u)) atTop
      (𝓝 ⟪X i j,Interior.shift s x (X l j)⟫) := by
  intro X V
  let e := fun i => Response.mesh (n i)
  have he : Vanishing e := Response.mesh_vanishing.comp hn
  have hw : Tendsto (fun u => position (e u) 0) atTop (𝓝 0) := by
    have h (b : Spacing) : position b 0 = 0 := by ext; simp [position]
    simp only [h]
    exact tendsto_const_nhds
  have hℓ : ∀ᶠ u in atTop, 4 ≤ (n u:ℝ) * a.val :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const a.property).eventually_ge_atTop 4
  have ha : ∀ᶠ u in atTop, (e u).val * ((n u:ℝ)*a.val) = a.val := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [show (e u).val = _ from Response.mesh_val hu,inv_mul_cancel_left₀ (by positivity)]
  have ht := Public.sample_limit W H k hk hν hS hl he hℓ ha hc hg hM s.regular hr hd
    (v := fun _ => 0) hw hv i j l j
  unfold X
  rw [Report.move s hr hd _ H k hk hM a]
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
  rw [Response.mesh_val hu,inv_inv]
  exact congrArg ((n u:ℝ)^6 * ·) (base ν (V u) (v u) i j l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
