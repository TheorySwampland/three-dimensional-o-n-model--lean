module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Spectrum.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! The rotation estimate holds along every heated mesh sequence whose
correlation length is large in physical units. The degree and the price
are chosen before the sequence. Together with the estimate in one block
this settles all pairs of adjacent nets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian Critical Filter Topology

theorem rotated (ht : Current.BoundedTwist) (S : LatticeFamily) (K : Set (FieldLaw 2))
    (W : Grid.Window) {k : ℕ} (hk : 4 ≤ k) : Rotated S K W k := by
  obtain ⟨A,hA,hrows⟩ := Detect.Mesh.Rotation.Cone.Pinch.rows ht
  obtain ⟨η,hη,c₀,hc₀,_,_,hg⟩ := Length.Remote.growth ht
  obtain ⟨p,B,hp,hp',hB,hpair⟩ := Detect.Mesh.Rotation.pairBound hg hη hc₀
  obtain ⟨α,hα,_,hframe⟩ := Detect.Mesh.Rotation.Angular.frame_estimate
  have hA' : 0 < Real.sqrt (2*A) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop
    (Chain.Report.floorCost W k)] with L hL
  obtain ⟨N,⟨hN,hNα⟩,hl,he⟩ := ((((eventually_ge_atTop ((L:ℝ)^18)).and
    ((tendsto_rpow_atTop hα).eventually_ge_atTop ((L:ℝ)^18))).and
      ((large_eventually p B).and (hframe _ hA')))).exists
  refine ⟨N,fun c hc Q _ b a z h => ?_⟩
  have hmesh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (meshRadius_tendsto h.fine)
  filter_upwards [hmesh.eventually_ge_atTop
      (max 1 (max (Real.exp (N^200)) (Real.exp (2*N^5))) / c),
    h.mass.eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    Tendsto.eventually_le_const zero_lt_one h.fine] with i hi hm h₁ R hlo hhi
  have hν := Detect.Row.of_band (b i)
  have hR := ((div_le_iff₀' hc).mp hi).trans hlo
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hr : Real.exp (N^200) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hr' : Real.exp (2*N^5) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hm₀ := m_nonneg (Length.in_band hν.band)
  have hu : (meshRadius (a i) : ℝ) ≤ (a i).val⁻¹ := by
    rw [meshRadius_eq_floor h₁]
    exact Nat.floor_le (inv_nonneg.mpr (a i).property.le)
  have hmass : R * Thermal.m (b i) ≤ 1 := by
    have h₂ := mul_le_mul_of_nonneg_right (hhi.trans (mul_le_mul_of_nonneg_left hu zero_le_four)) hm₀
    linarith only [h₂,hm]
  obtain ⟨P⟩ := Detect.Mesh.Rotation.Angular.frames hν hA (hrows _ _ hν)
    (Detect.Mesh.Rotation.Spectrum.hasCut hν hR₁)
  exact {
    control := ⟨hν,zero_lt_one.trans_le hR₁,p,B,hp,hp',hB,hl,hpair _ _ hν R hR₁ hmass⟩
    radius := hr'
    kmin := by exact_mod_cast hk
    large := hL
    degree := hN
    rotation := he R hr _ _ hν P (L^18) (by push_cast; linarith only [hNα,pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 18]) }

/-- The estimate in one block is the only input left. -/
theorem settled_of_twist (ht : Current.BoundedTwist) (S : LatticeFamily) (K : Set (FieldLaw 2)) :
    ∃ ξ γ : ℝ, 0 < ξ ∧ 0 < γ ∧ ∀ (d : Design) {m θ : ℝ}, 4 ≤ d.k → 0 < d.height → d.height ≤ m →
      20 ≤ m → 0 < θ → Detect.Mesh.Root.Block.LocalEstimate d.k d.window d.height m ξ θ →
      1 < d.A * γ → ∃ H : ℝ, 0 ≤ H ∧ d.Settled S K H 0 1 := by
  obtain ⟨ξ,γ,hξ,hγ,h⟩ := settled_of_local S K
  exact ⟨ξ,γ,hξ,hγ,fun d _ _ hk hd hm hm' hθ he hA =>
    h d hd hm hm' hθ he (rotated ht S K d.window hk) hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
