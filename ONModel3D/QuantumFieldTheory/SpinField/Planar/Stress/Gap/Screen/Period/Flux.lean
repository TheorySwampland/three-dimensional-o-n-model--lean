module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.Prism.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction

/-!
# The diametric flux and the standard cylinder curvature
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram LayerBridge
open scoped InnerProductSpace

namespace Flux

open Grid

variable {L : ℕ} [NeZero L]

def complete (z : inside L → Circle) (p : Vertex L (B L)) : Circle :=
  if h : p.1 ≠ 0 then z ⟨p,h⟩ else 1

def render (hL : 2 ≤ L) (η : Pattern 2 (Current.standardCylinder (L-1))) :
    SpinTable L (B L) :=
  complete (XY.points _ η ∘ equiv hL)

theorem render_inside (hL : 2 ≤ L) (η : Pattern 2 (Current.standardCylinder (L-1)))
    (p : inside L) : render hL η p.val = XY.point (η (equiv hL p)) := by
  rw [render, complete, dite_eq_left p.property]
  rfl

theorem render_zero (hL : 2 ≤ L) (η : Pattern 2 (Current.standardCylinder (L-1))) (z : B L) :
    render hL η (0,z) = 1 :=
  dite_eq_right (not_not.mpr rfl)

theorem pin_integral {F : SpinTable L (B L) → ℝ}
    (hf : ∀ σ, F (Twist.fixAngles (wall L (B L)) 1 σ) = F σ) :
    (∫ σ, F σ ∂XY.product (Vertex L (B L))) =
      ∫ z, F (complete z) ∂XY.product (inside L) := by
  let p : Vertex L (B L) → Prop := fun x => x.1 ≠ 0
  have hu := measurePreserving_piEquivPiSubtypeProd (fun _ : Vertex L (B L) => XY.uniform) p
  have h := hu.integral_comp' (fun z => F (complete z.1) * (1:ℝ))
  rw [integral_prod_mul (fun z => F (complete z)) (fun _ => 1),
    integral_const, probReal_univ, one_smul, mul_one] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [mul_one, ← hf σ]
  refine congrArg F (funext fun z => ?_)
  by_cases hz : z.1 = 0
  · simp [complete, Twist.fixAngles, wall, hz]
  · rw [complete, dite_eq_left hz, Twist.fixAngles, ite_eq_right (by simp [wall,hz])]
    rfl

theorem render_integral (hL : 2 ≤ L) {F : SpinTable L (B L) → ℝ}
    (hf : ∀ σ, F (Twist.fixAngles (wall L (B L)) 1 σ) = F σ) :
    (∫ σ, F σ ∂XY.product (Vertex L (B L))) =
      ∫ η, F (render hL η) ∂reference 2 (Current.standardCylinder (L-1)) := by
  let e := equiv hL
  have hp := measurePreserving_piCongrLeft (fun _ : inside L => XY.uniform) e.symm
  have h := hp.integral_comp' (fun z => F (complete z))
  have hu := (XY.points_preserving ↥(Current.standardCylinder (L-1))).integral_comp
    (XY.points _).measurableEmbedding (fun z => F (complete (z ∘ e)))
  rw [pin_integral hf]
  refine h.symm.trans (Eq.trans ?_ hu.symm)
  refine integral_congr_ae (.of_forall fun σ => congrArg (fun z => F (complete z)) ?_)
  funext x
  change MeasurableEquiv.piCongrLeft (fun _ => Circle) e.symm σ x = σ (e x)
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle)
    e.symm σ (e x))

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram LayerBridge
open scoped InnerProductSpace

namespace Flux

open Grid

variable {L : ℕ} [NeZero L]

open NonGaussian
open Current (standardCylinder faceSum)
open QFTModel.ONModel3D renaming weight → spinWeight

theorem coordinates (z : Spin 2) :
    XY.re (XY.point z) = z.val 0 ∧ XY.im (XY.point z) = z.val 1 := by
  have h := Critical.Amplitude.coords_points (fun _ : Unit => z)
  exact ⟨congrFun (congrArg Prod.fst h) (), congrFun (congrArg Prod.snd h) ()⟩

theorem bottom_spin (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) (z : B L) :
    render hL η (1,z) = XY.point (η (bottom hL z).val) := by
  let p : inside L := ⟨(1,z),one_ne hL⟩
  have he : equiv hL p = (bottom hL z).val :=
    Subtype.ext ((equiv_apply hL p).trans (bottom_apply hL z).symm)
  rw [← he]
  exact render_inside hL η p

theorem top_spin (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) (z : B L) :
    render hL η (-1,z) = XY.point (η (top hL z).val) := by
  let p : inside L := ⟨(-1,z),neg_ne_zero.mpr (one_ne hL)⟩
  have he : equiv hL p = (top hL z).val :=
    Subtype.ext ((equiv_apply hL p).trans (top_apply hL z).symm)
  rw [← he]
  exact render_inside hL η p

theorem bottom_side (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    side betaChi 1 (render hL η) = betaChi * faceSum (L-1) (-((L-1:ℕ):ℤ)) 1 η := by
  erw [side, faceSum, bottom_sum hL (fun x => (η x).val 1)]
  refine congrArg (betaChi * ·) (Finset.sum_congr rfl fun z _ => ?_)
  rw [bottom_spin, (coordinates _).2]

theorem top_side (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    side betaChi (-1) (render hL η) = betaChi * faceSum (L-1) ((L-1:ℕ):ℤ) 1 η := by
  erw [side, faceSum, top_sum hL (fun x => (η x).val 1)]
  refine congrArg (betaChi * ·) (Finset.sum_congr rfl fun z _ => ?_)
  rw [top_spin, (coordinates _).2]

def energy (σ : SpinTable L (B L)) (e : Edge L (B L) (H L)) : ℝ :=
  betaChi * XY.re (σ (start (u L) e) / σ (stop (v L) e))

theorem energy_bottom (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    (∑ z : B L, energy (render hL η) (0,Sum.inl z)) =
      betaChi * faceSum (L-1) (-((L-1:ℕ):ℤ)) 0 η := by
  erw [faceSum, bottom_sum hL (fun x => (η x).val 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change betaChi * XY.re (render hL η (0,z) / render hL η (0+1,z)) = _
  rw [zero_add, render_zero, bottom_spin, one_div]
  refine congrArg (betaChi * ·) (Eq.trans ?_ (coordinates _).1)
  simp [XY.re]

theorem energy_top (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    (∑ z : B L, energy (render hL η) (-1,Sum.inl z)) =
      betaChi * faceSum (L-1) ((L-1:ℕ):ℤ) 0 η := by
  erw [faceSum, top_sum hL (fun x => (η x).val 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change betaChi * XY.re (render hL η (-1,z) / render hL η (-1+1,z)) = _
  rw [neg_add_cancel, render_zero, top_spin, div_one, (coordinates _).1]

theorem energy_zero (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) (e : H L) :
    energy (render hL η) (0,Sum.inr e) = betaChi := by
  change betaChi * XY.re (render hL η (0,u L e) / render hL η (0,v L e)) = _
  rw [render_zero, render_zero, div_one]
  simp [XY.re]

theorem free_energy (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    Real.exp (∑ e : insideEdge L, energy (render hL η) e.val) =
      spinWeight betaChi (standardCylinder (L-1)) 0 η := by
  let σ := fillRegion (standardCylinder (L-1)) XY.aligned η
  have ha (p : inside L) : σ (place p.val) = η (equiv hL p) := by
    rw [← equiv_apply hL p]
    dsimp only [σ, fillRegion]
    exact dite_eq_left (equiv hL p).property
  rw [← Prism.freeWeight_fill betaChi _ XY.aligned η, Prism.freeWeight_eq_sum,
    ← Finset.sum_coe_sort (XY.Current.internalBonds (standardCylinder (L-1))), Finset.mul_sum]
  refine congrArg Real.exp ?_
  let F (e : FreeBond L) := betaChi * ⟪(σ e.val.1).val, (σ (target e.val)).val⟫_ℝ
  refine Eq.trans ?_ ((edgeEquiv hL).sum_comp F)
  refine Finset.sum_congr rfl fun e _ => ?_
  let p : inside L := ⟨start (u L) e.val, e.property.1⟩
  let q : inside L := ⟨stop (v L) e.val, e.property.2⟩
  dsimp only [F]
  rw [edgeEquiv_start, edgeEquiv_stop]
  change betaChi * XY.re (render hL η p.val / render hL η q.val) =
    betaChi * ⟪(σ (place p.val)).val, (σ (place q.val)).val⟫_ℝ
  rw [ha p, ha q, XY.inner_eq, render_inside, render_inside]

def cap (R : ℕ) (η : Pattern 2 (standardCylinder R)) : ℝ :=
  Real.exp (betaChi * (faceSum R R 0 η + faceSum R (-(R:ℤ)) 0 η))

def price (L : ℕ) := Real.exp (∑ _ : H L, betaChi)

theorem seam_explicit (hL : 2 ≤ L) (η : Pattern 2 (standardCylinder (L-1))) :
    seamValue (u L) (v L) betaChi (render hL η) =
      price L * (cap (L-1) η * spinWeight betaChi (standardCylinder (L-1)) 0 η) := by
  have he : Twist.fixAngles (wall L (B L)) 1 (render hL η) = render hL η := by
    funext ⟨t,z⟩
    by_cases h : t = 0
    · subst t
      simp [wall, Twist.fixAngles, render_zero]
    simp [wall, Twist.fixAngles, h]
  unfold seamValue
  simp only [XY.angleWeight, cutCharge, Twist.cut_apply, he, charge,
    Twist.edgeCharge_apply, Pi.one_apply, mul_one]
  change Real.exp (∑ e, energy (render hL η) e) = _
  rw [edges_sum hL, energy_bottom, energy_top, cap, price, ← free_energy hL,
    ← Real.exp_add, ← Real.exp_add]
  simp only [energy_zero]
  congr 1
  ring

theorem seam_pinned (σ : SpinTable L (B L)) :
    seamValue (u L) (v L) betaChi (Twist.fixAngles (wall L (B L)) 1 σ) =
      seamValue (u L) (v L) betaChi σ := by
  have h : Twist.fixAngles (wall L (B L)) 1 (Twist.fixAngles (wall L (B L)) 1 σ) =
      Twist.fixAngles (wall L (B L)) 1 σ := by
    funext p
    by_cases hp : p ∈ wall L (B L) <;> simp [Twist.fixAngles, hp]
  simp only [seamValue, XY.angleWeight, cutCharge, Twist.cut_apply, h]

theorem side_pinned {t : Time L} (ht : t ≠ 0) (σ : SpinTable L (B L)) :
    side betaChi t (Twist.fixAngles (wall L (B L)) 1 σ) = side betaChi t σ := by
  simp [side, Twist.fixAngles, wall, ht]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram LayerBridge
open scoped InnerProductSpace

namespace Flux

open Grid

variable {L : ℕ} [NeZero L]

open NonGaussian
open Current (standardCylinder faceSum)
open QFTModel.ONModel3D renaming weight → spinWeight

theorem normalize {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) (N D a : ℝ) :
    P * (a * N) / (P * D) = a * (N / Q) / (D / Q) := by
  rw [mul_div_mul_left _ _ hp.ne', ← mul_div_assoc, div_div_div_cancel_right₀ hq.ne']

def measured (R : ℕ) (η : Pattern 2 (standardCylinder R)) :=
  cap R η * faceSum R R 1 η * faceSum R (-(R:ℤ)) 1 η

theorem numerator (hL : 2 ≤ L) :
    let R := L-1
    (∫ σ, side betaChi (-1) σ * side betaChi 1 σ * seamValue (u L) (v L) betaChi σ
      ∂XY.product (Vertex L (B L))) =
      price L * (betaChi^2 *
        ∫ η, measured R η * spinWeight betaChi (standardCylinder R) 0 η
          ∂reference 2 (standardCylinder R)) := by
  intro R
  rw [render_integral hL (fun σ => by
    rw [side_pinned (neg_ne_zero.mpr (one_ne hL)), side_pinned (one_ne hL), seam_pinned]),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only [measured, R]
  rw [top_side, bottom_side, seam_explicit]
  ring

theorem denominator (hL : 2 ≤ L) :
    let R := L-1
    (∫ σ, seamValue (u L) (v L) betaChi σ ∂XY.product (Vertex L (B L))) =
      price L * ∫ η, cap R η * spinWeight betaChi (standardCylinder R) 0 η
        ∂reference 2 (standardCylinder R) := by
  intro R
  rw [render_integral hL seam_pinned]
  simp only [R, seam_explicit, integral_const_mul]

theorem aligned (hL : 2 ≤ L) :
    Flow.curvature (cutCharge L (u L) (v L)) (fun _ => betaChi) (sheet (0:Time L)) =
      Current.standardCurvature (L-1) := by
  rw [locked hL, Twist.average, numerator hL, denominator hL]
  have hp : 0 < price L := Real.exp_pos _
  exact normalize hp (StatisticalMechanics.partition_pos (N := 2) betaChi
    (standardCylinder (L-1)) 0) _ _ _

theorem total (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    K (u L) (v L) betaChi (L:Time L) 1 1 ≤ 4 * Current.standardCurvature (L-1) := by
  rw [diameter hL, ← aligned hL]
  have h := pinned_larger (J := fun _ => betaChi) (charge L (u L) (v L))
    (fun _ => NonGaussian.Threshold.betaChi_pos.le) (sheet (0:Time L)) (wall L (B L))
  exact mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
