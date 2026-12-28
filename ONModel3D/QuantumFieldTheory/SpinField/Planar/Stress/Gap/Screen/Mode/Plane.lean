module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Bridge

/-! # The pairing of a plane image and a radial contraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

open Stress.Geometry

variable {h : ℝ} {x : Point 2}

theorem inner_model (hc : Conformal K Δ) :
    Model K (Transport.inner 64) (Transport.innerWeight Δ 64) :=
  ⟨Transport.inner_placement hc (by norm_num),
    fun _ hx => Transport.inner_region (by norm_num) hx⟩

theorem outer_model (hc : Conformal K Δ) (hh : 128 ≤ h) :
    Model K (Transport.outer 64 h) (Transport.outerWeight Δ 64 h) :=
  ⟨Transport.outer_placement hc (by norm_num) hh,
    fun _ hx => Transport.outer_region (by norm_num) hh hx⟩

theorem unit_ratio (hh : 128 ≤ h) : UnitRadius (64/h) :=
  ⟨div_pos (by norm_num) (by linarith), (div_le_one (by linarith : 0 < h)).mpr (by linarith)⟩

theorem inner_shrink (h : ℝ) (x : Point 2) : (64/h) • Transport.inner 64 x = h⁻¹ • x := by
  rw [Transport.inner, smul_smul, show (64:ℝ)/h * 64⁻¹ = h⁻¹ by ring]

theorem outer_invert (hh : 128 ≤ h) (x : Point 2) :
    inversion (Transport.outer 64 h x) = h⁻¹ • Transport.plane h x := by
  rw [Transport.outer, inv_scale (by linarith : 0 < h/64), inv_twice, inv_div,
    inner_shrink]

theorem inner_factor (hh : 128 ≤ h) (Δ : ℝ) (x : Point 2) :
    (64/h)^Δ * Transport.innerWeight Δ 64 x = (h⁻¹)^Δ := by
  have hp := unit_ratio hh
  rw [Transport.innerWeight, ← Real.mul_rpow hp.1.le (by norm_num),
    show (64:ℝ)/h * 64⁻¹ = h⁻¹ by ring]

private theorem cancellation {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (Δ : ℝ) :
    (b * r⁻¹)^(-2*Δ) * (b^Δ * r^(-2*Δ)) = (b⁻¹)^Δ := by
  rw [Real.mul_rpow hb.le (inv_pos.mpr hr).le, Real.inv_rpow hr.le, Real.inv_rpow hb.le]
  have he : b^(-2*Δ) * b^Δ = (b^Δ)⁻¹ := by
    rw [← Real.rpow_add hb, show -2*Δ + Δ = -Δ by ring, Real.rpow_neg hb.le]
  rw [mul_mul_mul_comm, he, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', mul_one]

theorem outer_factor (hh : 128 ≤ h) (Δ : ℝ) (hx : x ∈ Transport.region) :
    inverseWeight Δ (Transport.outer 64 h) (Transport.outerWeight Δ 64 h) x =
      (h⁻¹)^Δ := by
  have hp : 0 < h/64 := by linarith
  have he := Transport.reflected_ne (by norm_num : (40:ℝ) ≤ 64) hh hx
  rw [inverseWeight, Transport.outerWeight, Transport.outer, radius_smul hp.le, inv_radius he,
    ← mul_assoc, cancellation hp (radius_pos he), inv_div]
  exact inner_factor hh Δ x

theorem reflected_rule (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : BoundedOrbit (magneticExtension K) Δ) (hh : 128 ≤ h) :
    PairRule K Δ (flow (magneticExtension K) Δ (64/h))
      (Transport.outer 64 h) (Transport.inner 64)
      (Transport.outerWeight Δ 64 h) (Transport.innerWeight Δ 64)
      (Transport.plane h) id (fun _ => 1) (fun _ => 1) := by
  intro m k l q x y hx hy
  have hf := magnetic_conformal hc
  have h₁ := (outer_model hf hh).good hx
  have h₂ := (inner_model hf).good hy
  have ht := unit_ratio hh
  have h₃ := h₂.shrink ht.1 ht.2
  have hi : Function.Injective (Fin.append (Transport.plane h ∘ x) (id ∘ y)) := by
    refine Fin.append_injective_iff.mpr
      ⟨(Shell.plane_involutive h).injective.comp hx.1, hy.1, ?_⟩
    intro i j hij
    have hb : 2*h - 18 ≤ radius (Transport.plane h (x i)) :=
      (Transport.plane_bounds hh (hx.2 i)).1
    have hu := (Collision.Ring.radius_le_two_norm (y j)).trans
      (mul_le_mul_of_nonneg_left (hy.2 j).2 (by norm_num))
    rw [show Transport.plane h (x i) = y j from hij] at hb
    rw [interaction_radius] at hu
    linarith
  refine ⟨hi, ?_⟩
  rw [point_flow hc ho ht q h₂]
  rw [point_pair (G := fun p => (64/h) • Transport.inner 64 p) hc l q h₁ h₃]
  have ha : (∏ i, inverseWeight Δ (Transport.outer 64 h) (Transport.outerWeight Δ 64 h)
      (x i)) = ∏ _i : Fin m, (h⁻¹)^Δ * 1 :=
    Finset.prod_congr rfl fun i _ => by rw [outer_factor hh _ (hx.2 i), mul_one]
  have hb : (∏ i, (64/h)^Δ * Transport.innerWeight Δ 64 (y i)) =
      ∏ _i : Fin k, (h⁻¹)^Δ * 1 :=
    Finset.prod_congr rfl fun i _ => by rw [inner_factor hh, mul_one]
  rw [ha, hb]
  have hx' : inversion ∘ Transport.outer 64 h ∘ x = h⁻¹ • (Transport.plane h ∘ x) :=
    funext fun i => outer_invert hh _
  have hy' : (fun p => (64/h) • Transport.inner 64 p) ∘ y = h⁻¹ • (id ∘ y) :=
    funext fun i => inner_shrink h _
  rw [hx', hy']
  exact (magnify hf (inv_pos.mpr (by linarith : 0 < h)) l q (fun _ => 1)
    (fun _ => 1) _ _ hi).symm

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

def reflect (b : ℕ) : Site → Site := axisReflection 2 (2*b)

theorem position_reflect (hr : 0 < r) (b : ℕ) (x : Site) :
    position (mesh r) (reflect b x) =
      Transport.plane ((b:ℝ)/r) (position (mesh r) x) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [reflect, Transport.plane, Shell.plane, position, axisReflection, mesh_val hr]
    field_simp
  · simp [reflect, Transport.plane, Shell.plane, position, axisReflection, hi]

theorem tracks_reflect {b : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun j => (b j:ℝ)/n j) atTop (𝓝 h)) :
    Tracks n (reflect ∘ b) (fun _ => 1) (Transport.plane h) (fun _ => 1) := by
  intro τ ht x y _ hx
  refine ⟨?_, tendsto_const_nhds⟩
  have hc : Continuous fun t : ℝ × Point 2 => Transport.plane t.1 t.2 :=
    continuous_snd.update 2 (by fun_prop)
  refine ((hc.tendsto _).comp ((hb.comp ht).prodMk_nhds hx)).congr' ?_
  filter_upwards [(hn.comp ht).eventually (eventually_gt_atTop 0)] with j hj
  exact (position_reflect hj _ _).symm

theorem tracks_id (n : ℕ → ℕ) :
    Tracks n (fun _ => id) (fun _ => 1) id (fun _ => 1) :=
  fun _ _ _ _ _ hx => ⟨hx,tendsto_const_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
