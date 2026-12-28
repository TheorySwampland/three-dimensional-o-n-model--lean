module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Transverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Reserve

/-! The vacuum endpoint is read from the unit two-point law.
For each neutral endpoint only a three-point identity near the
center is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

variable {c a : ℝ}

/-- A scalar test at a point in a punctured neighborhood of the origin. -/
def Dipole (i : Fin 3) (x : Magnetic K Δ) (c a : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∀ y : Point 2, y ≠ 0 → radius y < ε →
    ⟪x,pole K Δ y⟫_ℝ =
      c * (radius (location i) * radius (inversion (location i) - y)) ^ a

variable (h : Geometry K Δ)
include h

theorem Geometry.vacuum (i : Fin 3) :
    Dipole i (pole K Δ (location i)) 1 (-(2*Δ)) := by
  refine ⟨1,one_pos,fun y hy hy' => ?_⟩
  let x := location i
  have hx := pole_ne i
  have hx' := pole_inside i
  have hn : inversion x ≠ y := by
    intro he
    have hl := congrArg radius he
    rw [inv_radius hx] at hl
    exact hy'.not_ge (hl ▸ one_le_inv₀ (radius_pos hx) |>.mpr hx'.le)
  let u := Layer.one x hx hx' 0
  let v := Layer.one y hy hy' 0
  have hs : u.scale Δ = radius x ^ (2*Δ) := by
    change (∏ _ : Fin 1, radius x ^ (2*Δ)) = _
    rw [Fin.prod_univ_one]
  have hl : Fin.append u.label v.label = ![0,0] := by funext k; fin_cases k <;> rfl
  have he : Fin.append u.outer ((fun z => (1:ℝ) • z) ∘ v.point) = ![inversion x,y] := by
    simp only [one_smul]
    funext k
    fin_cases k <;> rfl
  have hr := Layer.normalized_read h.conformal h.bounded v u unit_one
  rw [Layer.normalized,smul_apply,flow_one h.conformal h.bounded,Real.one_rpow,inv_one,
    one_smul,hs,Real.one_rpow,one_mul] at hr
  rw [pole_word hx hx',pole_word hy hy',one_mul]
  refine hr.trans ?_
  erw [hl,he,h.pair 0 0 _ _ hn,ite_eq_left rfl]
  rw [interaction_radius,Real.mul_rpow (radius_pos hx).le (radius_pos (sub_ne_zero.mpr hn)).le,
    neg_mul,Real.rpow_neg (radius_pos hx).le]

theorem Geometry.flow_pole {z : Point 2} (hz : z ≠ 0) (hz' : radius z < 1)
    (ht : UnitRadius t) :
    normalized (magneticExtension K) Δ Δ t (pole K Δ z) = pole K Δ (t • z) := by
  have hg : Good (fun _ : Fin 1 => z) := (Layer.one z hz hz' 0).good
  rw [pole,normalized,smul_apply,flow_state h.conformal h.bounded ht _ hg,energy_eq Δ _ ht.1,
    Nat.cast_one,one_mul,inv_smul_smul₀ (Real.rpow_pos_of_pos ht.1 Δ).ne']
  rfl

theorem Dipole.read (hx : Dipole i x c a) (j : Fin 3) (b : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪x,normalized (magneticExtension K) Δ Δ t (pole K Δ (signed b (location j)))⟫_ℝ =
        c * (radius (location i) *
          radius (inversion (location i) - t • signed b (location j))) ^ a := by
  obtain ⟨ε,hε,hr⟩ := hx
  have hy : signed b (location j) ≠ 0 := by cases b <;> simp [signed,pole_ne]
  have hy' : radius (signed b (location j)) < 1 := by
    cases b <;> simp [signed,radius_neg,pole_inside]
  filter_upwards [Layer.eventually_unit,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with t ht he
  rw [h.flow_pole hy hy' ht]
  apply hr _ (smul_ne_zero ht.1.ne' hy)
  rw [radius_smul ht.1.le]
  exact (mul_le_of_le_one_right ht.1.le hy'.le).trans_lt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
