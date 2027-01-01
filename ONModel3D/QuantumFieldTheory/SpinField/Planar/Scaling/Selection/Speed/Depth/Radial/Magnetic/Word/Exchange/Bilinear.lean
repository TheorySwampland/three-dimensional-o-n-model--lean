module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fiber
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison functional is a measured two-ring expectation. Test it against a single signed residual and pay only its first absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

def paired (Q : Model Ω) (Y : Kernel Ω J) (T : Kernel Ω O)
    (u : J → Direction) (b : O → Direction) :=
  Q.law (report Y u * report T b)

variable {b : O → Direction}

theorem right (h : Q.Faithful (Y.join T) k r δ η)
    (hd : 0 ≤ δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hu : ∀ i, testNorm k r (u i) ≤ M) (hb : ∀ i, testNorm k r (b i) ≤ B) :
    testNorm k r (paired Q Y T u b) ≤ (1+δ)*(Q.fare Y k r u*B)+η*(M*B) := by
  rw [paired,report_mul]
  have he (i : J × O) : testNorm k r (u i.1*b i.2) ≤ testNorm k r (u i.1)*B :=
    (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_left (hb _) (apply_nonneg ..))
  refine (h.bound _ (mul_nonneg hM hB) (fun i => (he i).trans
      (mul_le_mul_of_nonneg_right (hu _) hB))).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  refine (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (Q.charge_nonneg (Y.join T) i)).trans_eq ?_
  rw [Fintype.sum_prod_type,Model.fare,sum_mul]
  exact sum_congr rfl fun i _ => by dsimp only; rw [← sum_mul,Q.left,mul_assoc]

theorem paired_symm (Q : Model Ω) (Y : Kernel Ω J) (T : Kernel Ω O)
    (u : J → Direction) (b : O → Direction) :
    paired Q Y T u b = paired Q T Y b u := by rw [paired,paired,mul_comm]

theorem scalar (Q : Model Ω) (Y : Kernel Ω J) (T : Kernel Ω O)
    (u v : J → Direction) (b : O → Direction) (x y : Direction) :
    paired Q Y T (fun i => x*u i-y*v i) b = x*paired Q Y T u b-y*paired Q Y T v b := by
  simp only [paired,Model.law,Pi.mul_apply,report,mul_sum,sum_mul,mul_sub,sub_mul,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open WordJet.Refine (wedge)

omit [Fintype J] in
theorem wedge_le (hu : ∀ i, testNorm k r (u i) ≤ B)
    (hv : ∀ i, testNorm k r (v i) ≤ B) (hB : 0 ≤ B) (i j : J) :
    testNorm k r (wedge u v i j) ≤ 2*B^2 := by
  rw [wedge]
  exact (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul (hu i) (hv j) (apply_nonneg ..) hB))
    ((map_mul_le_mul ..).trans (mul_le_mul (hv i) (hu j) (apply_nonneg ..) hB))).trans_eq (by ring))

theorem contract (h : Q.Faithful (Y.join T) k r δ η)
    (hd : 0 ≤ δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hu : ∀ i, testNorm k r (u i) ≤ B) (hv : ∀ i, testNorm k r (v i) ≤ B)
    (hb : ∀ i, testNorm k r (b i) ≤ M) :
    Q.fare Y k r (fun i => u i * paired Q Y T v b - v i * paired Q Y T u b) ≤
      (1+δ)*(Wedge.area Q Y k r u v * M) + η*(2*B^2*M) := by
  have he (i) : testNorm k r (u i * paired Q Y T v b - v i * paired Q Y T u b) ≤
      (1+δ)*(Q.fare Y k r (wedge u v i)*M)+η*(2*B^2*M) := by
    rw [← scalar]
    exact right h hd hM (by positivity) (wedge_le hu hv hB i) hb
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i)
    (Q.charge_nonneg Y i)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,Q.charge_total,one_mul]
  simp only [Wedge.area,Wedge.both,Model.fare,mul_sum,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
