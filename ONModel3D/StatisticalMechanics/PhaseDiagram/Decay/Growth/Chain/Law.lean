module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Mixture
public import Mathlib.Data.List.Permutation

/-! The marks of the open chain between two sites of a finite torus,
large-charge/orderhit.md (3) and (4): total mass, first moment, the
antisymmetric six-point difference and the odd moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped unitInterval
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.Critical.Charge.Needle
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation (law time time_bound time_measurable)

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] {β : ℝ}

/-- The mark at `x`, a number of the unit interval. -/
def mark (π : Site →+ T) (p : (T → Disc i j) × History T) (x : Site) : I :=
  ⟨discRadius (p.1 (π x)) ^ 2 * time (π x) p.2,
    mul_nonneg (sq_nonneg _) (time_bound _ _).1,
    (mul_le_mul (show discRadius (p.1 (π x)) ^ 2 ≤ 1 by
      rw [discRadius_sq]; exact sub_le_self _ (sq_nonneg _)) (time_bound _ _).2
        (time_bound _ _).1 zero_le_one).trans_eq (one_mul 1)⟩

theorem measurable_mark [Fintype T] (i j : Fin N) (π : Site →+ T) :
    Measurable (mark (i := i) (j := j) π) := by
  refine Measurable.of_eval fun x => ?_
  have hr : Measurable fun u : T → Disc i j => discRadius (u (π x)) ^ 2 :=
    (((continuous_discRadius i j).comp (continuous_apply (π x))).pow 2).measurable
  have hm : Measurable fun p : (T → Disc i j) × History T =>
      discRadius (p.1 (π x)) ^ 2 * time (π x) p.2 :=
    (hr.comp measurable_fst).mul ((time_measurable (π x)).comp measurable_snd)
  exact hm.subtype_mk

/-- The double labels at the sites of a list. -/
def doubles (X : List Site) : Multiset Site := ↑(X ++ X)

/-- Two ends together with the double labels at the sites of a list. -/
def ends (a b : Site) (X : List Site) : Multiset Site := ↑(a :: b :: (X ++ X))

theorem character_coe (π : Site →+ T) (X : List Site) :
    character π (X : Multiset Site) = Arm.labels (X.map π) := by
  simp [character,Arm.labels,List.map_map,Function.comp_def]

theorem character_double (π : Site →+ T) (X : List Site) :
    character π (doubles X) = Arm.labels (X.map π) ^ 2 := by
  rw [doubles,character_coe,List.map_append,sq,Arm.labels,List.map_append,List.prod_append]
  rfl

theorem character_ends (π : Site →+ T) (a b : Site) (X : List Site) :
    character π (ends a b X) = XY.evaluation (π a) * XY.evaluation (π b) * Arm.labels (X.map π) ^ 2 := by
  rw [ends,character_coe,List.map_cons,List.map_cons,Arm.labels_cons,Arm.labels_cons,mul_assoc,
    ← character_double,doubles,character_coe]

theorem radii_double (π : Site →+ T) (u : T → Disc i j) (X : List Site) :
    radii π u (doubles X) = (X.map fun x => discRadius (u (π x)) ^ 2).prod := by
  simp only [doubles,radii,Multiset.map_coe,Multiset.prod_coe,List.map_append,List.prod_append,
    ← List.prod_map_mul,sq]

theorem radii_ends (π : Site →+ T) (u : T → Disc i j) (a b : Site) (X : List Site) :
    radii π u (ends a b X) = discRadius (u (π a)) * discRadius (u (π b)) *
      (X.map fun x => discRadius (u (π x)) ^ 2).prod := by
  rw [← radii_double]
  simp [radii,ends,doubles,mul_assoc]

variable [Fintype T] [DecidableEq T] (hβ : 0 ≤ β) (π : Site →+ T) (u : T → Disc i j)

omit [DecidableEq T] in
theorem fourier_flip (p : XY.Charge T) :
    XY.fourier (phaseEdge π) (phaseCoupling β π u) p⁻¹ =
      XY.fourier (phaseEdge π) (phaseCoupling β π u) p := XY.Current.fourier_inv _ _ _

/-- The mass at a fixed transverse configuration. -/
theorem fixed_mass (a b : Site) :
    weight β π a b u * (law (graph hβ π u) (π a) (π b)).real Set.univ = moment β π {a} {b} u := by
  rw [Occupation.total_real,response_one,weight,moment]
  simp only [radii,character,Multiset.map_singleton,Multiset.prod_singleton]
  rfl

theorem fixed_first (a b x : Site) :
    weight β π a b u * (∫ h, discRadius (u (π x)) ^ 2 * time (π x) h ∂law (graph hβ π u) (π a) (π b)) =
      moment β π {x,x} {a,b} u / 2 := by
  have hf := pairResponse_eq (graph hβ π u) 1 (π a) (π b) (π x)
  simp only [Pi.one_apply,Real.sqrt_one,one_mul,Graph.weaken_one] at hf
  rw [integral_const_mul,Occupation.first,hf,← XY.Current.fourier_inv,inv_div]
  have hc : character π {x,x} / character π {a,b} =
      XY.evaluation (π x) ^ 2 / (XY.evaluation (π a) * XY.evaluation (π b)) := by
    simp [character,sq]
  have hr : radii π u {x,x} * radii π u {a,b} = discRadius (u (π x)) ^ 2 *
      (discRadius (u (π a)) * discRadius (u (π b))) := by simp [radii,sq]
  rw [moment,hc,hr,weight]
  change _ * (_ * (XY.fourier (phaseEdge π) (phaseCoupling β π u) _ / 2)) = _
  ring

theorem fixed_order (a b x y : Site) :
    |moment β π {a,x,x} {b,y,y} u - moment β π {b,x,x} {a,y,y} u| ≤
      4 * (weight β π a b u * ∫ h, (discRadius (u (π x)) ^ 2 * time (π x) h) *
        (discRadius (u (π y)) ^ 2 * time (π y) h) ∂law (graph hβ π u) (π a) (π b)) := by
  have hc (c d : Site) : character π {c,x,x} / character π {d,y,y} =
      XY.evaluation (π c) * XY.evaluation (π x) ^ 2 /
        (XY.evaluation (π d) * XY.evaluation (π y) ^ 2) := by simp [character,sq]
  have hr (c d : Site) : radii π u {c,x,x} * radii π u {d,y,y} =
      discRadius (u (π c)) * discRadius (u (π d)) *
        (discRadius (u (π x)) ^ 2 * discRadius (u (π y)) ^ 2) := by simp [radii]; ring
  have ho := Occupation.order (graph hβ π u) (π a) (π b) (π x) (π y)
  have hw : 0 ≤ weight β π a b u * (discRadius (u (π x)) ^ 2 * discRadius (u (π y)) ^ 2) :=
    mul_nonneg (weight_nonneg β π a b u) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [abs_sub_comm] at ho
  have he := mul_le_mul_of_nonneg_left ho hw
  rw [← abs_of_nonneg hw,← abs_mul,abs_of_nonneg hw] at he
  simp only [mul_mul_mul_comm (discRadius (u (π x)) ^ 2) _ (discRadius (u (π y)) ^ 2)]
  rw [integral_const_mul]
  refine (le_of_eq (congrArg abs ?_)).trans (he.trans_eq (by ring))
  rw [moment,moment,hc,hc,hr,hr,weight]
  change _ = _ * (XY.fourier (phaseEdge π) (phaseCoupling β π u) _ -
    XY.fourier (phaseEdge π) (phaseCoupling β π u) _)
  ring

/-- An odd moment costs at most the sum over all choices of the signs, with
one more positive than negative double label. -/
theorem fixed_odd (a b : Site) (w : List Site) (hw : Odd w.length) :
    weight β π a b u * (∫ h, (w.map fun x => discRadius (u (π x)) ^ 2 * time (π x) h).prod
        ∂law (graph hβ π u) (π a) (π b)) ≤
      (w.permutations.map fun v => moment β π (doubles (v.drop (w.length/2)))
        (ends a b (v.take (w.length/2))) u).sum := by
  let k := w.length/2
  let F (v : List Site) := moment β π (doubles (v.drop k)) (ends a b (v.take k)) u
  let ρ := (w.map fun x => discRadius (u (π x)) ^ 2).prod
  let φ (v : List Site) := XY.fourier (phaseEdge π) (phaseCoupling β π u)
    (character π (doubles (v.drop k)) / character π (ends a b (v.take k)))
  have hφ (v : List Site) : 0 ≤ φ v := XY.fourier_nonneg _ (phaseCoupling_nonneg hβ π u) _
  have hρ : 0 ≤ ρ := List.prod_nonneg fun r hr => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact sq_nonneg _
  have hF (v : List Site) (hv : v ∈ w.permutations) : F v = weight β π a b u * ρ * φ v := by
    have hp : ρ = ((v.take k).map fun x => discRadius (u (π x)) ^ 2).prod *
        ((v.drop k).map fun x => discRadius (u (π x)) ^ 2).prod := by
      rw [← List.prod_append,← List.map_append,List.take_append_drop]
      exact ((List.mem_permutations.mp hv).map _).prod_eq.symm
    simp only [F,moment,radii_double,radii_ends,hp,weight,φ]
    ring
  have hs : (w.permutations.map F).sum = weight β π a b u * ρ * (w.permutations.map φ).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left hF)
  change _ ≤ (w.permutations.map F).sum
  rw [hs]
  simp only [List.prod_map_mul,integral_const_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (weight_nonneg β π a b u) hρ)
  have hn : 0 ≤ (w.permutations.map φ).sum := List.sum_nonneg fun r hr => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact hφ v
  have ho := Occupation.odd (graph hβ π u) (π a) (π b) (w.map π) (by rwa [List.length_map]) hn ?_
  · simpa only [List.map_map,Function.comp_def] using ho
  intro X Y hp hl
  have hm := List.mem_permutations.mpr hp.symm
  rw [← List.map_permutations] at hm
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have hk : X.length = k := by
    have hz := hp.length_eq
    rw [List.length_map,List.length_append] at hz
    unfold k
    omega
  have hX : (v.take k).map π = X := by rw [List.map_take,he,← hk,List.take_left]
  have hY : (v.drop k).map π = Y := by rw [List.map_drop,he,← hk,List.drop_left]
  have hq : φ v ∈ w.permutations.map φ := List.mem_map_of_mem hv
  refine le_trans (le_of_eq ?_) (List.single_le_sum (fun r hr => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact hφ v) _ hq)
  simp only [φ]
  rw [← fourier_flip π u,inv_div,character_double,character_ends,hX,hY]
  change XY.fourier (phaseEdge π) (phaseCoupling β π u) _ = _
  congr 1
  rw [div_pow,mul_comm,mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
