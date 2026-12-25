module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Volume

/-! The third moment of the marks of an open chain with its sharp constant,
large-charge/orderhit.md (4). The mark in the middle has the sign of the ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open MeasureTheory Sector Arm StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

theorem three_moment_eq (a b x y z : I) :
    moment g a b [x,y,z] = (tagged g 1 (unit b + unit a + double x) (double y + double z) +
      tagged g 1 (unit b + unit a + double y) (double x + double z) +
      tagged g 1 (unit b + unit a + double z) (double x + double y)) / 8 := by
  have he (z : I) (w : List I) (p n : I → ℕ) : marked g (z::w) p n 1 =
      (marked g w (p + double z) n 1 + marked g w p (n + double z) 1) / 2 := by
    rw [marked_cons g zero_le_one,Pi.one_apply,sub_self,zero_mul,zero_add]
  have hu {p n : I → ℕ} (h : ∑ i, p i ≠ ∑ i, n i) : marked g [] p n 1 = 0 := unbalanced g h 1
  rw [moment,active,ContinuousMap.add_apply]
  simp only [he]
  rw [hu (p := unit b + unit a + double x + double y + double z) (n := 0)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a + double x + double y) (n := 0 + double z)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a + double x + double z) (n := 0 + double y)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a + double y + double z) (n := 0 + double x)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + unit a) (n := 0 + double x + double y + double z)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double x + double y + double z) (n := 0 + unit a)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double x + double y) (n := 0 + unit a + double z)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double x + double z) (n := 0 + unit a + double y)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double y + double z) (n := 0 + unit a + double x)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double x) (n := 0 + unit a + double y + double z)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double y) (n := 0 + unit a + double x + double z)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b + double z) (n := 0 + unit a + double x + double y)
      (by simp [Finset.sum_add_distrib]),
    hu (p := unit b) (n := 0 + unit a + double x + double y + double z)
      (by simp [Finset.sum_add_distrib])]
  simp only [zero_add]
  change _ = (marked g [] (unit b + unit a + double x) (double y + double z) 1 +
    marked g [] (unit b + unit a + double y) (double x + double z) 1 +
    marked g [] (unit b + unit a + double z) (double x + double y) 1) / 8
  ring

/-- The three choices of the middle mark. -/
theorem three (a b x y z : I) :
    (∫ h, ([x,y,z].map fun t => time t h).prod ∂law g a b) ≤
      (fourier g.charge g.coupling (evaluation y ^ 2 * evaluation z ^ 2 /
          (evaluation a * evaluation b * evaluation x ^ 2)) +
        fourier g.charge g.coupling (evaluation x ^ 2 * evaluation z ^ 2 /
          (evaluation a * evaluation b * evaluation y ^ 2)) +
        fourier g.charge g.coupling (evaluation x ^ 2 * evaluation y ^ 2 /
          (evaluation a * evaluation b * evaluation z ^ 2))) / 8 := by
  have hr (u v w : I) : tagged g 1 (unit b + unit a + double u) (double v + double w) =
      vacuum g 1 * fourier g.charge g.coupling (evaluation v ^ 2 * evaluation w ^ 2 /
        (evaluation a * evaluation b * evaluation u ^ 2)) := by
    rw [tagged_eq,residual_comm,residual_one,monomial_mul,monomial_mul,monomial_mul,charge_unit,
      charge_unit,charge_double,charge_double,charge_double,mul_comm (evaluation b)]
  refine (product_le g a b [x,y,z]).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr (le_of_eq ?_))
  rw [three_moment_eq,hr,hr,hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped unitInterval
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.Critical.Charge.Needle
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation (law time)

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β : ℝ}
  (hβ : 0 ≤ β) (π : Site →+ T)

theorem fixed_three (u : T → Disc i j) (a b x y z : Site) :
    weight β π a b u * (∫ h, ([x,y,z].map fun t => discRadius (u (π t)) ^ 2 * time (π t) h).prod
        ∂law (graph hβ π u) (π a) (π b)) ≤
      (moment β π {y,y,z,z} {a,b,x,x} u + moment β π {x,x,z,z} {a,b,y,y} u +
        moment β π {x,x,y,y} {a,b,z,z} u) / 8 := by
  let ρ := ([x,y,z].map fun t => discRadius (u (π t)) ^ 2).prod
  have hw : 0 ≤ weight β π a b u * ρ := mul_nonneg (weight_nonneg β π a b u) (by
    simp only [ρ,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    positivity)
  have hm (p q r : Site) (hp : discRadius (u (π q)) ^ 2 * discRadius (u (π r)) ^ 2 *
      discRadius (u (π p)) ^ 2 = ρ) : moment β π {q,q,r,r} {a,b,p,p} u = weight β π a b u * ρ *
      XY.fourier (phaseEdge π) (phaseCoupling β π u) (XY.evaluation (π q) ^ 2 *
        XY.evaluation (π r) ^ 2 / (XY.evaluation (π a) * XY.evaluation (π b) *
          XY.evaluation (π p) ^ 2)) := by
    have hc : character π {q,q,r,r} / character π {a,b,p,p} = XY.evaluation (π q) ^ 2 *
        XY.evaluation (π r) ^ 2 / (XY.evaluation (π a) * XY.evaluation (π b) *
          XY.evaluation (π p) ^ 2) := by simp [character,sq,mul_assoc]
    have hr : radii π u {q,q,r,r} * radii π u {a,b,p,p} =
        discRadius (u (π a)) * discRadius (u (π b)) * ρ := by
      rw [← hp]
      simp [radii]
      ring
    rw [moment,hc,hr,weight]
    ring
  simp only [List.prod_map_mul,integral_const_mul]
  rw [← mul_assoc]
  have ho := mul_le_mul_of_nonneg_left (Occupation.three (graph hβ π u) (π a) (π b) (π x) (π y) (π z)) hw
  refine (le_of_eq rfl).trans (ho.trans (le_of_eq ?_))
  rw [hm x y z (by simp [ρ]; ring),hm y x z (by simp [ρ]; ring),hm z x y (by simp [ρ]; ring)]
  change _ * ((XY.fourier (phaseEdge π) (phaseCoupling β π u) _ +
    XY.fourier (phaseEdge π) (phaseCoupling β π u) _ +
    XY.fourier (phaseEdge π) (phaseCoupling β π u) _) / 8) = _
  ring

theorem mixture_three (h : i ≠ j) (a b x y z : Site) :
    (∫ s, (s x : ℝ) * s y * s z ∂mixture hβ i j π {(a,b)} fun _ => 1) ≤
      (table i j (torusState N β π) {y,y,z,z} {a,b,x,x} +
        table i j (torusState N β π) {x,x,z,z} {a,b,y,y} +
        table i j (torusState N β π) {x,x,y,y} {a,b,z,z}) / 8 := by
  have he (s : Site → I) : (s x : ℝ) * s y * s z = ([x,y,z].map fun t => (s t : ℝ)).prod := by
    simp [mul_assoc]
  simp only [he]
  rw [integral_mixture hβ π _ (fun _ => zero_le_one) (list_measurable _) (list_bound _),
    Finset.sum_singleton,one_mul]
  have hm (P M : Multiset Site) := integrable_moment i j β π P M
  have hs : (∫ u, (moment β π {y,y,z,z} {a,b,x,x} u + moment β π {x,x,z,z} {a,b,y,y} u +
      moment β π {x,x,y,y} {a,b,z,z} u) / 8 ∂discProduct i j T) =
      (table i j (torusState N β π) {y,y,z,z} {a,b,x,x} +
        table i j (torusState N β π) {x,x,z,z} {a,b,y,y} +
        table i j (torusState N β π) {x,x,y,y} {a,b,z,z}) / 8 := by
    have ha : Integrable (fun u => moment β π {y,y,z,z} {a,b,x,x} u + moment β π {x,x,z,z} {a,b,y,y} u)
      (discProduct i j T) := (hm _ _).add (hm _ _)
    simp only [table_moment π h]
    rw [integral_div,integral_add ha (hm _ _),integral_add (hm _ _) (hm _ _)]
  rw [← hs]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (weight_nonneg β π _ _ u)
    (integral_nonneg fun h => list_nonneg [x,y,z] _))
    ((((integrable_moment i j β π _ _).add (integrable_moment i j β π _ _)).add
      (integrable_moment i j β π _ _)).div_const 8)
    (Eventually.of_forall fun u => fixed_three hβ π u a b x y z)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
