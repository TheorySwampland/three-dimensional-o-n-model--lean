module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Lift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Continuous

/-! Adjoin a family of scalar linear readings of a table. The
readings act on arbitrary functions. They commute with the finite
coefficient equations even when the choice of formal representatives
has unbounded coefficients over the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Module PowerSeries Selection.Terminal Selection.Projection

variable {Ω E α ι : Type} (T : Observation ι α) (z : Ω → α)
    (L : E → Dual ℂ (Ω → ℂ))

def move (v : List ι) (ω : Ω) := v.foldl T.shift (z ω)

def combine [Zero E] : Observation ι (E × List ι) where
  seed p := L p.1 (fun ω => T.seed (move T z p.2 ω))
  shift p i := (p.1,p.2 ++ [i])
  row _ := (0,[])

private theorem distribute {J : Type} (s : Finset J) (L : Dual ℂ (Ω → ℂ)) (f : J → Ω → ℂ) :
    L (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, L (f j) := by
  rw [← map_sum]
  exact congrArg L (funext fun _ => (Finset.sum_apply _ _ _).symm)

private theorem factor (L : Dual ℂ (Ω → ℂ)) (f : Ω → ℂ) (c : ℂ) :
    L (fun ω => f ω * c) = L f * c := by
  have he : (fun ω => f ω * c) = c • f := funext fun ω => mul_comm _ _
  rw [he,map_smul,smul_eq_mul,mul_comm]

variable [Fintype ι]

theorem combine_lift [Zero E] (a : Arc ι) (x : E) (v : List ι) (n : ℕ) :
    coeff n ((combine T z L).lift a (x,v)) =
      L x (fun ω => coeff n (T.lift a (move T z v ω))) := by
  let Y (p : E × List ι) : Series := PowerSeries.mk fun k =>
    L p.1 (fun ω => coeff k (T.lift a (move T z p.2 ω)))
  have h : (combine T z L).Controlled a Y := by
    constructor
    · intro p
      unfold Y
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk]
      simp only [coeff_zero_eq_constantCoeff_apply,(T.controlled a).1]
      rfl
    rintro ⟨y,w⟩
    apply PowerSeries.ext
    intro k
    unfold Y
    rw [coeff_derivative,coeff_mk,← factor]
    simp only [← coeff_derivative,(T.controlled a).2,map_sum,coeff_mul]
    rw [distribute]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [distribute]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [factor,coeff_mk]
    simp only [combine,move,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [← h.unique ((combine T z L).controlled a)]
  exact coeff_mk _ _

variable {T} {F : ι → Formal ι}

theorem combine_jets [Zero E] (hj : Linear.JetReading F T) :
    Linear.JetReading F (combine T z L) := by
  rintro ⟨x,v⟩
  choose p hp using fun ω => hj (move T z v ω)
  let B : Dual ℂ (Dual ℂ (Formal ι)) :=
    (L x).comp
      ({ toFun := fun q ω => q (p ω)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Dual ℂ (Formal ι) →ₗ[ℂ] (Ω → ℂ))
  refine ⟨fun d => B (MvPowerSeries.coeff d),fun b hb n hf => ?_⟩
  rw [combine_lift]
  exact (congrArg (L x) (funext fun ω => hp ω b hb n hf)).trans (finite_row B b hb n)

theorem combine_continuous [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : ∀ f, ∃ A : E →L[ℝ] ℂ, ∀ x, A x = L x f) :
    ContinuousReading F (combine T z L) (fun x => (x,[])) := by
  intro a _ n _
  obtain ⟨A,hA⟩ := hL (fun ω => coeff n (T.lift a (move T z [] ω)))
  exact ⟨A,fun x => (hA x).trans (combine_lift T z L a x [] n).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
