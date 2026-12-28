module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Diagram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! The two actual unoriented matchings, sharing only the edge
multiplicities. Their distribution uses the number of independent
orientations of each matching. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open MeasureTheory StatisticalMechanics PhaseDiagram XY.Current
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} (R : Rotor V E)

def Draw := Σ n : E ⊕ V → ℕ, Stitch (At R n) × Stitch (At R n)

instance : MeasurableSpace (Draw R) := ⊤

instance : MeasurableSingletonClass (Draw R) := ⟨fun _ => trivial⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

instance : Countable (Draw R) := by unfold Draw; infer_instance

variable {R} {n : E ⊕ V → ℕ}

def intensity (P : Stitch (At R n)) :=
  dimension P / denominator (At R n) 0

theorem intensity_pos (P : Stitch (At R n)) : 0 < intensity P :=
  div_pos (dimension_pos P) (denominator_pos _ _)

theorem intensity_sum (R : Rotor V E) (n : E ⊕ V → ℕ) :
    (∑ P : Stitch (At R n), intensity P) = copies R n 0 := by
  simp only [intensity,← Finset.sum_div,zero_count]
  exact mul_div_cancel_left₀ _ (denominator_pos _ _).ne'

def marked (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) :=
  (∑ e : Marks (At R n) P k, positions R n k b P e) / denominator (At R n) k

theorem marked_nonneg (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) :
    0 ≤ marked k b P :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg zero_le_one le_rfl) (denominator_pos _ _).le

theorem marked_sum (R : Rotor V E) (n : E ⊕ V → ℕ) (k : V → ℕ) (b : V → Bool) :
    (∑ P : Stitch (At R n), marked k b P) = copies R n (fun x => source (k x) (b x)) := by
  simp only [marked,← Finset.sum_div,position_count]
  exact mul_div_cancel_left₀ _ (denominator_pos _ _).ne'

def ratio (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) := marked k b P / intensity P

theorem ratio_nonneg (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) :
    0 ≤ ratio k b P := div_nonneg (marked_nonneg _ _ _) (intensity_pos P).le

theorem ratio_mul (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) :
    ratio k b P * intensity P = marked k b P := div_mul_cancel₀ _ (intensity_pos P).ne'

def density (ω : Draw R) :=
  weight R ω.1 * (intensity ω.2.1 * intensity ω.2.2)

theorem density_nonneg (ω : Draw R) : 0 ≤ density ω :=
  mul_nonneg (weight_nonneg _ _) (mul_nonneg (intensity_pos _).le (intensity_pos _).le)

theorem sum_two (R : Rotor V E) (n : E ⊕ V → ℕ)
    (f g : Stitch (At R n) → ℝ) :
    (∑ t : Stitch (At R n) × Stitch (At R n), weight R n * (f t.1 * g t.2)) =
      weight R n * ((∑ P, f P) * ∑ P, g P) := by
  rw [← Finset.mul_sum,Fintype.sum_prod_type,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

theorem hasSum_draw {f : Draw R → ℝ} {C : ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (h : HasSum (fun n => ∑ t : Stitch (At R n) × Stitch (At R n), f ⟨n,t⟩) C) :
    HasSum f C := by
  have hs (n) : HasSum (fun t : Stitch (At R n) × Stitch (At R n) => f ⟨n,t⟩)
      (∑ t : Stitch (At R n) × Stitch (At R n), f ⟨n,t⟩) := hasSum_fintype _
  apply h.sigma_of_hasSum hs
  refine (summable_sigma_of_nonneg (f := f) hf).mpr ⟨fun n => (hs n).summable,?_⟩
  exact h.summable.congr fun n => (hs n).tsum_eq.symm

theorem density_sum (R : Rotor V E) : HasSum (density (R := R)) 1 := by
  apply hasSum_draw density_nonneg
  refine (vacuum R).congr_fun fun n => ?_
  rw [← intensity_sum]
  exact sum_two R n intensity intensity

def pmf (R : Rotor V E) : PMF (Draw R) :=
  ⟨fun ω => ENNReal.ofReal (density ω),by
    have he : ∑' ω : Draw R, ENNReal.ofReal (density ω) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg density_nonneg (density_sum R).summable,
        (density_sum R).tsum_eq,ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def law (R : Rotor V E) := (pmf R).toMeasure

instance (R : Rotor V E) : IsProbabilityMeasure (law R) := by unfold law; infer_instance

theorem singleton (ω : Draw R) : law R {ω} = ENNReal.ofReal (density ω) :=
  (pmf R).toMeasure_apply_singleton ω (measurableSet_singleton _)

theorem paired_integral (R : Rotor V E) (A B : V → ℤ) (k l : V → ℕ) (b c : V → Bool)
    (hk : A+B = fun x => source (k x) (b x))
    (hl : A-B = fun x => source (l x) (c x)) :
    Integrable (fun ω : Draw R => ratio k b ω.2.1 * ratio l c ω.2.2) (law R) ∧
    (∫ ω : Draw R, ratio k b ω.2.1 * ratio l c ω.2.2 ∂law R) =
      R.read (integerCharge A) * R.read (integerCharge B) := by
  refine (integral_of_weighted_sum singleton density_nonneg (fun ω : Draw R =>
    mul_nonneg (ratio_nonneg k b ω.2.1) (ratio_nonneg l c ω.2.2)) ?_)
  apply hasSum_draw (fun _ => mul_nonneg (mul_nonneg (ratio_nonneg ..)
    (ratio_nonneg ..)) (density_nonneg _))
  refine (replica R A B).congr_fun (fun n => ?_)
  rw [hk,hl,← marked_sum,← marked_sum,← sum_two]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ratio k b t.1 * ratio l c t.2 * (weight R n * (intensity t.1 * intensity t.2)) = _
  rw [mul_left_comm,mul_mul_mul_comm (ratio ..),ratio_mul,ratio_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
