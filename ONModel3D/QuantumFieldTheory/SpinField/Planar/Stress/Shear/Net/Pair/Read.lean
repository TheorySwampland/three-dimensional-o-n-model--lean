module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior

/-! The two inverse points in the unit ball are the relative inverse
directions multiplied by the physical radius. The field dimensions
and the two volume Jacobians cancel exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

open Window (unitTest unit_support unit_compact unit_apply)
open Shear.Positive (outside scaled places)
open Matrix

theorem Far.exterior (h : Far x r f g) (Δ : ℝ) (i : Fin 2) :
    Window.Exterior ((block f g i).map (unitTest Δ r x)) := by
  let a := unitTest Δ r x f
  let b := unitTest Δ r x g
  have he : (block f g i).map (unitTest Δ r x) = block a b i := by
    have he : unitTest Δ r x ∘ ![f,g] = ![a,b] := by funext j; fin_cases j <;> rfl
    simp only [block, Block.map, he]
  have hd : Disjoint (tsupport ⇑a) (tsupport ⇑b) := Set.disjoint_left.mpr
    (fun _ hf hg => Set.disjoint_left.mp h.apart (unit_support Δ r x f hf)
      (unit_support Δ r x g hg))
  rw [he]
  constructor
  · intro j
    change Fin 2 at j
    fin_cases j
    · exact unit_compact Δ r x h.left
    · exact unit_compact Δ r x h.right
  · intro j y hy
    change Fin 2 at j
    have hp : r.val < radius ((r.val • y + x) - x) := by
      fin_cases j
      · exact h.first _ (unit_support Δ r x f hy)
      · exact h.second _ (unit_support Δ r x g hy)
    rw [add_sub_cancel_right, radius_smul r.property.le] at hp
    exact (lt_mul_iff_one_lt_right r.property).mp hp
  · intro j k hjk
    change Fin 2 at j k
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hjk rfl).elim

def atom (K : Kernel 2) (Δ : ℝ) (i : Fin 2) (v : Points) (t : ℝ) : Magnetic K Δ :=
  t ^ (2*Δ) • state (magneticExtension K) Δ ![i,i] (places v.1 v.2 t)

def unscale (x : Point 2) (r : Spacing) (y : Config 2 2) : Config 2 2 :=
  r.val⁻¹ • (y - fun _ => x)

theorem inverse_unscale (x : Point 2) (r : Spacing) (y : Config 2 2) :
    inversion ∘ unscale x r y =
      places (relative x y).1 (relative x y).2 r.val := by
  have he (u : Point 2) : inversion (r.val⁻¹ • u) = r.val • inversion u := by
    by_cases hu : u = 0
    · simp [hu, inversion]
    rw [Positive.inv_place u hu (inv_pos.mpr r.property), inv_inv]
  funext i
  change inversion (r.val⁻¹ • (y i - x)) = _
  rw [he]
  fin_cases i <;> rfl

theorem outside_unscale (K : Kernel 2) (Δ : ℝ) (i : Fin 2) (x : Point 2)
    (r : Spacing) (y : Config 2 2) :
    outside K Δ ![i,i] (unscale x r y) =
      (r.val ^ (2*Δ) * weight Δ (relative x y)) • atom K Δ i (relative x y) r.val := by
  let v := relative x y
  have hw : (∏ j, radius (inversion (unscale x r y j)) ^ (2*Δ)) =
      r.val ^ (2*Δ) * weight Δ v * r.val ^ (2*Δ) := by
    change (∏ j, radius ((inversion ∘ unscale x r y) j) ^ (2*Δ)) = _
    rw [inverse_unscale]
    simp only [places, Fin.prod_univ_two, cons_val_zero, cons_val_one, weight, v,
      radius_smul r.property.le, Real.mul_rpow r.property.le (show 0 ≤ radius _ from Real.sqrt_nonneg _)]
    ring
  rw [outside, hw, inverse_unscale, atom, smul_smul]

def mass (f g : RealTest) (y : Config 2 2) := f (y 0) * g (y 1)

theorem mass_unscale (Δ : ℝ) (i : Fin 2) (f g : RealTest) (x : Point 2)
    (r : Spacing) (y : Config 2 2) :
    Window.mass ((block f g i).map (unitTest Δ r x)).f (unscale x r y) =
      ((r.val ^ (Δ - 3))⁻¹)^2 * mass f g y := by
  change (∏ j : Fin 2, unitTest Δ r x (![f,g] j) (unscale x r y j)) = _
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, unit_apply, unscale, Pi.smul_apply,
    Pi.sub_apply, smul_inv_smul₀ r.property.ne', sub_add_cancel, mass]
  ring

theorem scale_cancel (Δ : ℝ) (r : Spacing) :
    (r.val ^ 6)⁻¹ * ((r.val ^ (Δ - 3))⁻¹)^2 * r.val ^ (2*Δ) = 1 := by
  rw [Real.rpow_sub r.property, show 2*Δ = Δ+Δ by ring, Real.rpow_add r.property,
    show r.val ^ (3:ℝ) = r.val ^ (3:ℕ) by norm_num]
  have h₁ := (Real.rpow_pos_of_pos r.property Δ).ne'
  have h₂ := r.property.ne'
  field_simp

def response (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (t : ℝ)
    (f g : RealTest) (i : Fin 2) (y : Config 2 2) : ℝ :=
  mass f g y * (weight Δ (relative x y) * ⟪V,atom K Δ i (relative x y) t⟫)

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem probe_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (P : localSpace μ x r.val) (hf : Far x r f g) (i : Fin 2) :
    ⟪(P : Space μ), probe hm f g i⟫ =
      ∫ y, response K Δ (Window.contraction hν hS h hm x r P) x r.val f g i y := by
  have he := Window.exterior_read hν hS h hm x r P (hf.exterior Δ i)
  rw [Window.unplace, raw_block] at he
  let V := Window.contraction hν hS h hm x r P
  let F := fun w : Config 2 2 => Window.mass ((block f g i).map (unitTest Δ r x)).f w *
    ⟪V,outside K Δ ![i,i] w⟫
  refine he.trans ((integral_unscale x r F).trans ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (r.val ^ 6)⁻¹ * (Window.mass ((block f g i).map (unitTest Δ r x)).f (unscale x r y) *
    ⟪V,outside K Δ ![i,i] (unscale x r y)⟫) =
    mass f g y * (weight Δ (relative x y) * ⟪V,atom K Δ i (relative x y) r.val⟫)
  rw [mass_unscale, outside_unscale, real_inner_smul_right]
  conv_rhs => rw [← one_mul (mass _ _ _), ← scale_cancel Δ r]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
