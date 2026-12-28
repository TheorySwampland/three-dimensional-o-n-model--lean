module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover

/-! The response of two face fields of strength βχ on the standard
cylinder agrees with the curvature in the twist hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open LeeYang MeasureTheory Stiffness.Slab
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

theorem cross_eq_projection {V E : Type} [Fintype V] [Fintype E]
    (u v : E → V) (J : E → ℝ) (a b : V → ℝ) :
    cross u v J a b = LeeYang.mean (N := 2) (act 0 u v J (a+b))
        (fun σ => projection a 1 σ * projection b 1 σ) := by
  have he (σ : V → Spin 2) : projection a 1 σ * projection b 1 σ =
      ∑ x, ∑ y, a x * b y * ((σ x).val 1 * (σ y).val 1) := by
    rw [projection, projection, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  exact (mean_double (F := fun x y (σ : V → Spin 2) => (σ x).val 1 * (σ y).val 1)
    (continuous_act _ _ _ _ _) (fun x y =>
      (ExternalField.Decay.continuous_coord x _).mul
        (ExternalField.Decay.continuous_coord y _)) (fun x y => a x * b y)).symm

theorem exp_exchange (D : Finset Site) (η : Pattern 2 D) (β : ℝ) :
    Real.exp (exchange (start D) (stop D) (fun _ => β) η) = weight β D 0 η := by
  let f (e : LatticeBond) := ⟪field D 0 η e.1, field D 0 η (target e)⟫_ℝ
  have he : ∑ e ∈ internalBonds D, f e = ∑ e ∈ incidentBonds D, f e := by
    refine Finset.sum_subset XY.Current.internal_subset ?_
    intro e _ hn
    by_cases h : e.1 ∈ D
    · have ht : target e ∉ D := fun ht => hn (mem_internal.mpr ⟨h,ht⟩)
      simp [f, field, ht]
    · simp [f, field, h]
  change _ = Real.exp (β * ∑ e ∈ incidentBonds D, f e)
  rw [← he, Finset.sum_subtype (internalBonds D) (p := fun e => e ∈ internalBonds D)
    (fun _ => Iff.rfl), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨hl,hr⟩ := mem_internal.mp e.property
  simp only [f,field,dite_eq_left hl,dite_eq_left hr,start,stop]

def sliceField (D : Finset Site) (z : ℤ) (x : ↥D) : ℝ :=
  if x.val 0 = z then betaChi else 0

theorem slice_projection (r : ℕ) (z : ℤ) (j : Fin 2) (η : Pattern 2 (Current.standardCylinder r)) :
    projection (N := 2) (sliceField (Current.standardCylinder r) z) j η =
      betaChi * Current.faceSum r z j η := by
  unfold projection Current.faceSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.val 0 = z <;> simp [sliceField,h]

open Current (standardCylinder standardCurvature faceSum)

theorem latticeCross_standard (r : ℕ) :
    latticeCross (standardCylinder r) (sliceField (standardCylinder r) r)
      (sliceField (standardCylinder r) (-(r : ℤ))) = standardCurvature r := by
  let D := standardCylinder r
  let a := sliceField D r
  let b := sliceField D (-(r : ℤ))
  let H := act (N := 2) 0 (start D) (stop D) (fun _ => betaChi) (a+b)
  let w (η : Pattern 2 D) := Real.exp (betaChi * (faceSum r r 0 η + faceSum r (-(r : ℤ)) 0 η))
  have ha (η : Pattern 2 D) (j : Fin ↑(2 : ℕ+)) :
      projection (N := 2) a j η = betaChi * faceSum r r j η := slice_projection _ _ _ _
  have hb (η : Pattern 2 D) (j : Fin ↑(2 : ℕ+)) :
      projection (N := 2) b j η = betaChi * faceSum r (-(r : ℤ)) j η := slice_projection _ _ _ _
  have hw (η : Pattern 2 D) : Real.exp (H η) = w η * weight betaChi D 0 η := by
    have hp : projection (a+b) 0 η = projection a 0 η + projection b 0 η := by
      simp [projection,add_mul,Finset.sum_add_distrib]
    unfold H act w
    rw [Real.exp_add, exp_exchange, hp, mul_add]
    rw [ha, hb, mul_comm]
    rfl
  have hf (η : Pattern 2 D) :
      projection a 1 η * projection b 1 η * Real.exp (H η) =
      betaChi ^ 2 * (w η * faceSum r r 1 η * faceSum r (-(r : ℤ)) 1 η * weight betaChi D 0 η) := by
    rw [hw]
    rw [ha, hb]
    ring!
  rw [latticeCross, cross_eq_projection, LeeYang.mean, LeeYang.partition]
  change (∫ η, projection a 1 η * projection b 1 η * Real.exp (H η) ∂reference 2 D) /
      (∫ η, Real.exp (H η) ∂reference 2 D) =
    betaChi ^ 2 * finiteExpectation betaChi D 0
      (fun η => w η * faceSum r r 1 η * faceSum r (-(r : ℤ)) 1 η) /
        finiteExpectation betaChi D 0 w
  simp only [hf]
  simp only [hw, integral_const_mul, finiteExpectation]
  rw [← mul_div_assoc, div_div_div_cancel_right₀
    (StatisticalMechanics.partition_pos (N := 2) betaChi D 0).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
