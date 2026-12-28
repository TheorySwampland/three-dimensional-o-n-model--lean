module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Tensor

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Reconstruction and conservation of the entire spin-two primary from
either of the two local probes. All assertions are in the magnetic space. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

open Fixed Stress.Visible.Spin

variable {q : ℝ} {c : Part}

def component (c : Part) (T : Family (Primary G Δ 3)) : Space G Δ :=
  match c with
  | .diagonal => (T 0 0).val - (T 1 1).val
  | .shear => (T 0 1).val

theorem Sector.primary (hs : Sector c x)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 3))
    (hg : Gain (spin G) Δ q) (hq : 2 < q) (hx : x ∈ Band G Δ p) (hp : p ≤ 3) :
    x ∈ Primary G Δ 3 := by
  have hl := hg.lowest hc hb hx (by linarith only [hq,hp]) hs.internal hs.even
  exact ⟨hs.quarter.endpoint hc hb hl hf (band_mono hp hx),hl⟩

theorem zero_below (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (hp : p < d) (he : Eigen G Δ d x) : x = 0 := by
  obtain ⟨r,hr⟩ := exists_regular
  have h := band_lower hc hb hx hr.radius
  rw [he r hr.radius,norm_smul_of_nonneg (Real.rpow_nonneg hr.radius.1.le _),
    ← mul_assoc,← Real.rpow_add hr.radius.1] at h
  by_contra hn
  have hb' := Real.rpow_lt_one hr.radius.1.le hr.lt_one (show 0 < -p+d by linarith)
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hb').not_ge h

open Real

theorem Sector.tensor (hs : Sector c x)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Primary G Δ 3) :
    ∃ T, Covariant (angles hc hb 3) T ∧ component c T = x ∧
      ∀ j (f : Raw), (∑ i, ⟪(T i j).val,K₀ G Δ i f⟫_ℝ) = 0 := by
  let R := turns hc hb 3
  let u : Primary G Δ 3 := ⟨x,hx⟩
  have hu : R.X.move (π/2) u = -u := Subtype.ext hs.quarter
  have hy : R.Y.move π u = halfSign c • u := Subtype.ext hs.left
  have hz : R.Z.move π u = halfSign c • u := Subtype.ext hs.right
  have hpos := angular_positive hc hb 3
  cases c
  · simp only [halfSign,one_smul] at hy hz
    obtain ⟨T,hT,he⟩ := R.exists_diagonal hpos le_rfl hu hy hz
    exact ⟨T,hT,congrArg Subtype.val he,divergence hc hb hT⟩
  · simp only [halfSign,neg_one_smul] at hy hz
    obtain ⟨T,hT,he⟩ := R.exists_shear hpos le_rfl hu hy hz
    exact ⟨T,hT,congrArg Subtype.val he,divergence hc hb hT⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
