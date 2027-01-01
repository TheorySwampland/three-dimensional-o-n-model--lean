module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate a pair of raw readings on a common fine cylinder. Real tests suffice before the two reference factors are restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

variable {I J : Type} [Fintype I] [Fintype J]
    {a : Site} {f g : (↥S → A) → ℝ} {P : Kernel (↥S → A) I}
    {V : Kernel (↥S → A) J} {u : I → ℝ} {v : J → ℝ}

def Move (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ)
    (x : X) (S : Finset Site) (k : ℕ) (M η : ℝ) : Prop :=
  ∀ a : Site, ‖a‖ ≤ M → ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
    testNorm k 1 (Profile.test U s n f x - Profile.test U s n (moved a f) x) ≤ η

def follows (a : Site) (f g : (↥S → A) → ℝ) :=
  ∀ w : Site → A, f (view S (fun i => w (a+i))) = g (view S w)

theorem divide (h : Baseline U s n) (x : X) (f : (↥S → A) → ℝ) (hM : 0 < M) :
    (table h S x).raw f = C M * Profile.test U s n (fun y => f y/M) x := by
  rw [table_raw]
  simp only [Profile.test,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hM.ne']

theorem translate_bounded [Nonempty A] {D : ℝ} (h : Baseline U s n)
    (hc : Consistent U s n) (hv : Move U s n x S k D η) (ha : ‖a‖ ≤ D)
    (ht : follows a f g) (hM : 0 < M) (hf : ∀ y, |f y| ≤ M) :
    testNorm k 1 ((table h S x).raw f - (table h S x).raw g) ≤ M*η := by
  have he : Profile.test U s n (moved a (fun y => f y/M)) =
      Profile.test U s n (fun y => g y/M) :=
    translate hc a (fun w => congrArg (· / M) (ht w))
  rw [divide h x f hM,divide h x g hM,← mul_sub,test_scale,abs_of_pos hM,← he]
  exact mul_le_mul_of_nonneg_left (hv a ha _ (fun y => by
    rw [abs_div,abs_of_pos hM]; exact (div_le_one hM).mpr (hf y))) hM.le

def value (P : Kernel (↥S → A) I) (u : I → ℝ) (y : ↥S → A) :=
  ∑ i, P.prob y i * u i

omit [Fintype A] in
theorem value_le (P : Kernel (↥S → A) I) (hu : ∀ i, |u i| ≤ M) (y : ↥S → A) :
    |value P u y| ≤ M := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => show |P.prob y i * u i| ≤ P.prob y i * M from ?_).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (P.nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hu _) (P.nonneg ..)
  rw [← sum_mul,P.total,one_mul]

theorem paired_raw (Q : Model (↥S → A)) (P : Kernel (↥S → A) I)
    (V : Kernel (↥S → A) J) (u : I → ℝ) (v : J → ℝ) (a b : Direction) :
    paired Q P V (fun i => C (u i)*a) (fun j => C (v j)*b) =
      Q.raw (value P u * value V v) * (a*b) := by
  rw [paired,Model.raw,← Q.law_mul]
  refine congrArg Q.law (funext fun y => ?_)
  have he {H : Type} [Fintype H] (R : Kernel (↥S → A) H) (v : H → ℝ) (b : Direction) :
      report R (fun i => C (v i)*b) y = C (value R v y)*b := by
    simp only [value,map_sum,map_mul,report,sum_mul,mul_assoc]
  rw [Pi.mul_apply,Pi.mul_apply,he,he,map_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
