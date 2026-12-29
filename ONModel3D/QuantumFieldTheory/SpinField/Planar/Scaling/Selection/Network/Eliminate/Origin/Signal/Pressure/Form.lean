module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed

/-! A smooth majorant bounds the quadratic forms of all supported
lattice coefficients in the actual axial field unit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics Stress Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.ContactGrid
open Stress.Fixed.Gap.Report (scalar scalar_continuous)
open Equator.Rigid (axialUnit axialUnit_limit Growth)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem scalar_sq {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) (V : Finset Site) (c : Site → ℝ) :
    spinForm ν V c = 2 * ∫ σ, scalar V c 0 σ ^ 2 ∂ν.toMeasure := by
  have hs := (NonGaussian.Threshold.reflected hν).2.1
  have ht := (NonGaussian.Threshold.state_of_free hν).stationary
  let f (x y : Site) (σ : Ω) := c x * c y * ((σ x).val 0 * (σ y).val 0)
  have hf (x y : Site) : Integrable (f x y) ν.toMeasure :=
    (((coordinate_bounded x 0).mul (coordinate_bounded y 0)).smul (c x * c y)).integrable ν
  have he (σ : Ω) : scalar V c 0 σ ^ 2 = ∑ x ∈ V, ∑ y ∈ V, f x y σ := by
    rw [scalar, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hf x y)]
  simp only [integral_finsetSum _ (fun y _ => hf _ y), f, integral_const_mul,
    hs.coordinate_pair ht 0, PNat.val_ofNat, Nat.cast_ofNat, Finset.mul_sum]
  unfold spinForm
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem form_moment {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (f : RealTest) (V : Finset Site) (hV : ∀ x ∉ V, f (position a x) = 0) :
    spinForm ν V (fun x => (a.val ^ 3 * (z a).val) * f (position a x)) =
      2 * mixedMoment (law ν S z a) (fun _ : Fin 2 => componentTest (N := 2) 0 f) := by
  let w (x : Site) := (a.val ^ 3 * (z a).val) * f (position a x)
  have he (σ : Ω) : scalar V w 0 σ =
      ((z a).val • S a σ) (componentTest (N := 2) 0 f) := by
    refine Eq.trans ?_ (spin_evaluation (b := a) hS z (0 : Fin 2) hV σ).symm
    unfold scalar
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((a.val ^ 3 * (z a).val) * f (position a x)) * (σ x).val 0 =
      a.val ^ 3 * (f (position a x) * ((z a).val * (σ x).val 0))
    ring
  rw [scalar_sq hν, law, (lattice_scaled hS z).mixedMoment_map]
  simp only [Fin.prod_const]
  exact congrArg (2 * ·) (integral_congr_ae (.of_forall fun σ => congrArg (· ^ 2) (he σ)))

/-- The window shape may vary with the mesh, and the bound is independent
of the coefficients at all sites in the chosen physical ball. -/
theorem form_bound {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (K R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ (Y : Finset Site) (c : Site → ℝ),
      (∀ x ∈ Y, ‖position (a i) x‖ ≤ R) →
      (∀ x ∈ Y, |c x| ≤ K * ((a i).val ^ 3 * (axialUnit hν (a i)).val)) →
      spinForm ν Y (fun x => |c x|) ≤ B := by
  classical
  obtain ⟨f, hf, hnonneg, hbig⟩ := Gap.Report.smooth_majorant R |K| (abs_nonneg _)
  obtain ⟨_, hgrowth⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨a, ha, hl⟩
  let G : Fin 2 → SpinTest 2 := fun _ => componentTest (N := 2) 0 f
  let M := 2 * mixedMoment (Equator.Rigid.normalizedLaw Q) G
  have hlim : Tendsto (fun i => 2 * mixedMoment (law ν S (axialUnit hν) (a i)) G)
      atTop (𝓝 M) :=
    (((axialUnit_limit hν hS hp ha hl (hgrowth.unit hν hS hp hQ)).2 2 G).2.2).const_mul 2
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const ((le_abs_self M).trans_lt (lt_add_one _))]
    with i hi Y c hloc hcoeff
  let V := Y ∪ (finite_position_support (a i) hf).toFinset
  let u := (a i).val ^ 3 * (axialUnit hν (a i)).val
  let w (x : Site) := u * f (position (a i) x)
  have hY : Y ⊆ V := Finset.subset_union_left
  have hV (x : Site) (hx : x ∉ V) : f (position (a i) x) = 0 := by
    by_contra! h
    exact hx (Finset.mem_union_right _ ((finite_position_support _ hf).mem_toFinset.mpr h))
  have hu : 0 ≤ u := mul_nonneg (pow_nonneg (a i).property.le _) (axialUnit hν (a i)).property.le
  have hw (x : Site) : 0 ≤ w x := mul_nonneg hu (hnonneg _)
  have hc (x : Site) (hx : x ∈ Y) : |c x| ≤ w x :=
    (hcoeff x hx).trans ((mul_le_mul_of_nonneg_right
      ((le_abs_self K).trans (hbig _ (hloc x hx))) hu).trans_eq (mul_comm _ _))
  have hpos := (NonGaussian.Threshold.reflected hν).2.2.twoPoint_nonneg
  have hmon : spinForm ν Y (fun x => |c x|) ≤ spinForm ν Y w :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hc x hx) (hc y hy) (abs_nonneg _) (hw x)) (hpos _)
  have hle : spinForm ν Y w ≤ spinForm ν V w := by
    unfold spinForm
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hY ?_).trans ?_
    · exact fun y _ _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hpos _)
    · exact Finset.sum_le_sum_of_subset_of_nonneg hY fun x _ _ =>
        Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hpos _)
  exact hmon.trans (hle.trans ((form_moment hν hS (axialUnit hν) (a i) f V hV).trans_le hi.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
