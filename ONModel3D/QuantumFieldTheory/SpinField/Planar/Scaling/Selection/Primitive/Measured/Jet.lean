module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Parameter

/-! Euler differentiation on a finite jet is intrinsic. Its use
keeps the derivative of a stationary reading in the same quotient,
including at the highest retained coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured

open PowerSeries Selection.Terminal Selection.Valuation Selection.Linear
open UniqueCFT.Rigidity.Arc (Jet)

variable {n : ℕ}

theorem reduction_dvd (x : Series) (n : ℕ) : reduction n x = 0 ↔ X^(n+1) ∣ x := by
  rw [reduction_zero,X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff]

def euler (n : ℕ) (x : Jet ℂ n) : Jet ℂ n :=
  reduction n (E ((reduction_surjective n x).choose))

theorem euler_apply (x : Series) (n : ℕ) : euler n (reduction n x) = reduction n (E x) := by
  rw [euler,← sub_eq_zero,← map_sub,← map_sub,reduction_dvd]
  apply E_dvd
  rw [← reduction_dvd,map_sub,sub_eq_zero]
  exact (reduction_surjective n _).choose_spec

theorem top {u : Jet ℂ n} (h : reduction n (X : Series) * u = 0) :
    ∀ l, ∀ hl : l < n, Jet.truncate hl.le u = 0 := by
  obtain ⟨x,rfl⟩ := reduction_surjective n u
  rw [← map_mul,reduction_dvd,pow_succ',mul_dvd_mul_iff_left PowerSeries.X_ne_zero] at h
  intro l hl
  rw [Probe.truncate_reduction,reduction_dvd]
  exact (pow_dvd_pow _ hl).trans h

variable {ι α : Type} [Fintype ι] (T : Observation ι α) (a : Arc ι)

theorem euler_lift (z : α) : E (T.lift a z) =
    ∑ i, T.lift a (T.shift z i) * E (a (MvPowerSeries.X i)) := by
  rw [E_apply,(T.controlled a).2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem jet_unique (y : α → Jet ℂ n) (h0 : ∀ z, Jet.constant ℂ n (y z) = T.seed z)
    (he : ∀ z, euler n (y z) =
      ∑ i, y (T.shift z i) * euler n (reduction n (a (MvPowerSeries.X i)))) (z : α) :
    reduction n (T.lift a z) = y z := by
  choose Y hY using fun w => reduction_surjective n (y w)
  have hy (w) : constantCoeff (Y w) = T.seed w := by rw [← constant_reduction n,hY,h0]
  let v : Variation ι α := (fun w => T.lift a w - Y w,0)
  have hv (w) : constantCoeff (v.1 w) = 0 := by
    change constantCoeff (T.lift a w-Y w) = 0
    rw [map_sub,(T.controlled a).1,hy,sub_self]
  have hd (w) : X^(n+1) ∣ error T a w v := by
    have hh : reduction n (E (Y w)) = reduction n (∑ i, Y (T.shift w i) *
        E (a (MvPowerSeries.X i))) := by
      rw [← euler_apply,hY,he,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hY,euler_apply]
    rw [← reduction_dvd]
    change reduction n (E (T.lift a w - Y w) -
      ∑ i, ((T.lift a (T.shift w i)-Y (T.shift w i)) * E (a (MvPowerSeries.X i)) +
        T.lift a (T.shift w i) * E 0)) = 0
    simp only [map_sub E,map_zero E,mul_zero,add_zero,euler_lift,sub_mul,
      Finset.sum_sub_distrib,map_sub (reduction n),hh,sub_self]
  have ht := estimate hv (fun _ => dvd_zero _) hd z
  change X^(n+1) ∣ T.lift a z - Y z at ht
  rwa [← reduction_dvd,map_sub,hY,sub_eq_zero] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured
end

/-! Convert column equations in a stationary quotient to the operator
identities needed for the leading-order test. Multiplying velocity by
the parameter removes the ambiguity of its highest jet. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured

open PowerSeries Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι : Type} [Fintype ι] {n : ℕ}

def columns (V : ι → Column ι n) : Operator ι n where
  toFun w := ∑ i, w i • V i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]

theorem columns_apply (V : ι → Column ι n) (w : Column ι n) (j : ι) :
    columns V w j = ∑ i, w i * V i j := by
  change (∑ i, w i • V i) j = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem zero_columns {V : ι → Column ι n} (h : ∀ i j, Jet.constant ℂ n (V i j) = 0) :
    Infinitesimal (columns V) := by
  intro w j
  simp only [columns_apply,map_sum,map_mul,h,mul_zero,Finset.sum_const_zero]

theorem normalized_columns [DecidableEq ι] {V : ι → Column ι n}
    (h : ∀ i j, Jet.constant ℂ n (V i j) = if i = j then 1 else 0) :
    Infinitesimal (columns V-1) := by
  intro w j
  rw [LinearMap.sub_apply,one_apply_eq_self,Pi.sub_apply,map_sub,columns_apply,map_sum]
  simp [map_mul,h,mul_ite]

omit [Fintype ι] in
theorem top_velocity {H : Operator ι n} {a : Arc ι}
    (h : H (fun i => euler n (reduction n (a (MvPowerSeries.X i)))) =
      fun i => euler n (reduction n (a (MvPowerSeries.X i)))) :
    TopLayer (H (velocityJet n a) - velocityJet n a) := by
  let x := reduction n (X : Series)
  have he : (fun i => euler n (reduction n (a (MvPowerSeries.X i)))) = x • velocityJet n a := by
    funext i
    rw [euler_apply,Linear.E_apply,map_mul]
    rfl
  rw [he,map_smul] at h
  have hz : x • (H (velocityJet n a)-velocityJet n a) = 0 := by
    rw [smul_sub,h,sub_self]
  exact fun l hl i => top (congrFun hz i) l hl

theorem intertwining {D : Operator ι n} {V : ι → Column ι n}
    {F : ι → MvPowerSeries ι ℂ} {a : Arc ι}
    (h : ∀ j, ∑ i, reduction n (a (MvPowerSeries.pderiv j (F i))) • V i =
      evolution D (V j)) (w : Column ι n) :
    columns V (linearization F a n w) = evolution D (columns V w) := by
  change (∑ i, (∑ j, reduction n (a (MvPowerSeries.pderiv j (F i))) * w j) • V i) =
    evolution D (∑ j, w j • V j)
  simp only [Finset.sum_smul,map_sum,map_smul,← h,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured
end

/-! Recover the value and response rate of an observation system
using only finite Euler equations for its scalar readings. The
response derivative at order n needs values through order n, although
the response itself is then determined only through order n. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured

open PowerSeries Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι α : Type} [Fintype ι] {n : ℕ}

def Equation (T : Observation ι α) (x : Column ι n) (y : α → Jet ℂ n) : Prop :=
  ∀ z, Jet.constant ℂ n (y z) = T.seed z ∧
    euler n (y z) = ∑ i, y (T.shift z i) * euler n (x i)

def generator (T : Observation ι α) (y : α → Jet ℂ n) : Operator ι n :=
  columns (fun j i => y (T.shift (T.row i) j))

variable {T : Observation ι α} {x : Column ι n} {y : α → Jet ℂ n}

theorem Equation.infinitesimal (h : Equation T x y)
    (hz : ∀ i j, T.seed (T.shift (T.row i) j) = 0) : Infinitesimal (generator T y) :=
  zero_columns fun _ _ => ((h _).1).trans (hz _ _)

theorem Equation.agrees (h : Equation T x y) {a : Arc ι}
    (hx : ∀ i, x i = reduction n (a (MvPowerSeries.X i))) (z : α) :
    reduction n (T.lift a z) = y z := by
  apply jet_unique T a y (fun w => (h w).1) _ z
  intro w
  simp only [← hx]
  exact (h w).2

theorem Equation.velocity (h : Equation T x y) {a : Arc ι}
    (hx : ∀ i, x i = reduction n (a (MvPowerSeries.X i))) :
    generator T y (velocityJet n a) = rate n (T.response a) := by
  funext i
  change columns _ _ i = reduction n (derivative (T.lift a (T.row i)))
  rw [columns_apply,(T.controlled a).2,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,h.agrees hx,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Measured
end
