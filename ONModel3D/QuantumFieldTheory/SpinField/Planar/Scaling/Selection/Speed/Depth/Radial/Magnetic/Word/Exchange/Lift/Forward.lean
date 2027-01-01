module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Discard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded scalar test for each sign controls the total variation at every retained order of the one-block transition. This costs the number of coefficients only. -/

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

def block (K : Channel b A) (S : Finset Site) : Kernel (↥(K.support S) → A) (↥S → A) where
  prob y z := (K.block S y).mass z
  nonneg y z := ((K.block S y).positive z).le
  total y := (K.block S y).total

def difference (hp : Baseline U s n) (hq : Baseline U s (n+1)) (K : Channel b A)
    (S : Finset Site) (x : X) (z : ↥S → A) :=
  (table hp (K.support S) x).raw (fun y => (K.block S y).mass z) - (table hq S x).weight z

theorem signed (hp : Baseline U s n) (hq : Baseline U s (n+1)) (K : Channel b A)
    (x : X) (f : (↥S → A) → ℝ) (d : ℕ) :
    ∑ z, coeff d (difference hp hq K S x z) * f z =
      (∑ y, (∑ z, (K.block S y).mass z * f z) * U n (K.support S) y s d (fun _ => x)) -
      ∑ z, f z * U (n+1) S z s d (fun _ => x) := by
  simp only [difference,table_raw]
  simp only [Profile.test,table,Profile.ray,map_sub,map_sum,coeff_C_mul,
    coeff_mk,sub_mul,sum_sub_distrib,sum_mul]
  rw [sum_comm]
  exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => mul_comm ..)

theorem cost (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (h : Survey.Advances K (U n) (U (n+1)) s x k N η) (hs : S ⊆ box N) :
    ∑ z, testNorm k 1 (difference hp hq K S x z) ≤ ((k:ℝ)+1)*η := by
  have hh (d : ℕ) (hd : d ≤ k) :
      ∑ z, |coeff d (difference hp hq K S x z)| ≤ η := by
    let g z := coeff d (difference hp hq K S x z)
    let f (z : ↥S → A) : ℝ := if 0 ≤ g z then 1 else -1
    have hf (z) : |f z| ≤ 1 := by unfold f; split <;> simp
    have he (z) : |g z| = g z*f z := by
      unfold f
      split
      · rename_i h₀
        rw [abs_of_nonneg h₀,mul_one]
      · rename_i h₀
        rw [abs_of_neg (lt_of_not_ge h₀),mul_neg_one]
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => he z)) ?_
    exact (signed hp hq K x f d).trans_le (le_trans (le_abs_self _) (h d hd S hs f hf))
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  rw [sum_comm]
  refine (sum_le_sum fun d hd => hh d (Nat.le_of_lt_succ (mem_range.mp hd))).trans_eq ?_
  simp [nsmul_eq_mul]

theorem forward (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (h : Survey.Advances K (U n) (U (n+1)) s x k N η) (hs : S ⊆ box N)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hM : 0 ≤ M)
    {f : (↥S → A) → Direction} (hf : ∀ z, testNorm k r (f z) ≤ M) :
    testNorm k r ((table hp (K.support S) x).law (report (block K S) f) -
      (table hq S x).law f) ≤ ((k:ℝ)+1)*η*M := by
  have he : (table hp (K.support S) x).law (report (block K S) f) -
      (table hq S x).law f = ∑ z, difference hp hq K S x z * f z := by
    simp only [Model.law,report,block,difference,Model.raw,mul_sum,sub_mul,sum_mul,
      sum_sub_distrib,mul_assoc]
    rw [sum_comm]
  rw [he]
  refine (map_sum_le_sum ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (cost hp hq h hs) hM))
  rw [sum_mul]
  exact sum_le_sum fun z _ => (map_mul_le_mul ..).trans
    (mul_le_mul (TreeJet.norm_scale hr hu _ _) (hf z) (apply_nonneg ..) (apply_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
