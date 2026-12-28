module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Cartesian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Magnet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair

/-! The two real magnetic vectors are strong radial limits at any
single recovered law. Their normalization follows from the common
Cartesian representatives and planar spin symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Fusion.Odd.Magnet (base approach leg projection)
open NonGaussian (betaChi)
open Crossing (Spectrum)
open Uniqueness (Realizes)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ}


theorem Sample.two {ν : Collision.State} {z : Collision.UnitFn} {u : ℕ → ℕ} {c : ℝ}
    (h : Sample ν z K Δ c u) (hk : Conformal K Δ) (ha : K 2 ![0,0] ![0,Pi.single 0 1] = 1) :
    UnitTwoPoint K Δ := by
  intro i j x y he
  change Fin 2 at i j
  have hx : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr he
  have hl := h.fixed ![i,j] hx
  have ht := h.fixed ![0,0] hx
  have hs (k : ℕ) : NonGaussian.Harmonic.Spatial.index k ∘ ![x,y] =
      ![NonGaussian.Harmonic.Spatial.index k x,NonGaussian.Harmonic.Spatial.index k y] := by
    funext r
    fin_cases r <;> rfl
  split
  next hi =>
    refine (mul_left_cancel₀ (pow_pos h.pos 2).ne' (tendsto_nhds_unique hl
      (ht.congr fun k => ?_))).trans (Crossing.pair_of_axis hk ha he)
    rw [hs,Equator.Magnetic.pair_formula h.control.free,
      Equator.Magnetic.pair_formula h.control.free,ite_eq_left (by rfl),ite_eq_left (show
        (![i,j] : Fin 2 → Fin 2) 0 = ![i,j] 1 from hi)]
  next hi =>
    refine (mul_eq_zero.mp (tendsto_nhds_unique hl
      ((tendsto_const_nhds (x := (0:ℝ))).congr fun k => ?_))).resolve_left (pow_pos h.pos _).ne'
    rw [hs,Equator.Magnetic.pair_formula h.control.free,ite_eq_right (show
      (![i,j] : Fin 2 → Fin 2) 0 ≠ ![i,j] 1 from hi),mul_zero]

/-- The properties of the separated radial kernel used for
constructing point states. -/
structure Geometry (K : Kernel 2) (Δ : ℝ) : Prop where
  conformal : (magneticExtension K).IsConformal (fun _ => Δ)
  bounded : BoundedOrbit (magneticExtension K) Δ
  continuous : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y
  pair : UnitTwoPoint K Δ

theorem geometry {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {μ : Spectrum} {hS : IsRawField S} {u : ℕ → ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (h : Realizes ν S f u Q)
    (d : Bond.Radial Q Δ μ) : Geometry d.K Δ := by
  obtain ⟨_,hs⟩ := sample hν hf hb h.cluster d
  exact ⟨Sphere.conformal d hν hS hf h,Sphere.orbit d hν hS hf h,
    fun m l _ hy => (d.separated m l).1.continuousOn.continuousAt
      ((Stress.Fixed.Construction.isOpen_injective_config _).mem_nhds hy),
    hs.two d.conformal d.axis⟩

namespace Geometry

variable (h : Geometry K Δ)

include h in
theorem read (i : Fin 2) (b : Word) :
    Tendsto (fun s => ⟪vector (magneticExtension K) Δ b,approach K Δ i s⟫_ℝ)
      (𝓝[>] 0) (𝓝 ((b.scale Δ)⁻¹ * Layer.readZero K b i)) := by
  let v (s : ℝ) := Fin.append b.outer (fun _ : Fin 1 => s • Magnet.center)
  have hv : Continuous v := by
    refine continuous_pi fun j => ?_
    cases j using Fin.addCases with
    | left j => simp only [v,Fin.append_left]; exact continuous_const
    | right j => simp only [v,Fin.append_right]; fun_prop
  have hy : Function.Injective (v 0) := by
    refine Fin.append_injective_iff.mpr ⟨b.outer_distinct,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro j _
    rw [zero_smul]
    exact inv_ne (b.nonzero j)
  have ht := ((h.continuous _ (Fin.append b.label (fun _ : Fin 1 => i)) _ hy).tendsto.comp
    (hv.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto).const_mul (b.scale Δ)⁻¹
  simp only [v,zero_smul,Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [Layer.eventually_unit] with s hs
  rw [approach,base,Layer.normalized_read h.conformal h.bounded _ _ hs]
  simp only [leg,Layer.one,Nat.cast_one,sub_self,zero_mul,Real.rpow_zero,one_mul]
  rfl

include h in
theorem gram (i j : Fin 2) :
    Tendsto (fun p : ℝ × ℝ => ⟪approach K Δ i p.1,approach K Δ j p.2⟫_ℝ)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (if i = j then 1 else 0)) := by
  rw [← Magnet.value h.pair]
  refine ((h.read j (leg i)).comp Magnet.product_near).congr' ?_
  filter_upwards [tendsto_fst.eventually Layer.eventually_unit,
    tendsto_snd.eventually Layer.eventually_unit] with p h₁ h₂
  simp only [Function.comp_apply,approach,base,Layer.normalized,smul_apply,
    real_inner_smul_left,real_inner_smul_right,flow_inner h.conformal h.bounded h₁ h₂,
    Real.mul_rpow h₁.1.le h₂.1.le,mul_inv]
  ring

include h in
theorem limit (i : Fin 2) :
    Tendsto (approach K Δ i) (𝓝[>] 0) (𝓝 (Magnet.state K Δ i)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (Magnet.cauchy (h.gram i i)))

include h in
theorem orthonormal : Orthonormal ℝ (Magnet.state K Δ) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  have ht := ((h.limit i).comp tendsto_fst).inner (𝕜 := ℝ) ((h.limit j).comp tendsto_snd)
  exact tendsto_nhds_unique ht (h.gram i j)

include h in
theorem eigen (i : Fin 2) :
    Eigen (magneticExtension K) Δ Δ (Magnet.state K Δ i) := by
  intro t ht
  have hm : Tendsto (fun s : ℝ => t*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).const_mul t
    filter_upwards [Layer.eventually_unit] with s hs using mul_pos ht.1 hs.1
  have ha := (h.limit i).comp hm
  refine tendsto_nhds_unique ((flow (magneticExtension K) Δ t).continuous.tendsto _ |>.comp
    (h.limit i)) ((ha.const_smul (t^Δ)).congr' ?_)
  filter_upwards [Layer.eventually_unit] with s hs
  simp only [Function.comp_apply,approach,Layer.normalized,smul_apply,map_smul,
    flow_mul h.conformal h.bounded ht hs,Real.mul_rpow ht.1.le hs.1.le,mul_inv,smul_smul,
    ← mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht.1 Δ).ne',one_mul]

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
