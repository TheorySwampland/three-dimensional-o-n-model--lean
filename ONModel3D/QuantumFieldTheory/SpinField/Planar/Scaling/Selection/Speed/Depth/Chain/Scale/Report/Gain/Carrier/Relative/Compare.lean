module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Reconstruct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare two local energies under the second report law. The
outside correction remains a function of the shell. It does not
use the common likelihood window on the whole box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (project positive record)
open Meet.Taylor (table loss direction)
open Real (log exp)
open Interior (sharp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k m n a J : ℕ} {d D δ κ : ℝ}
    {f g : ∀ r, Word A r → ℝ}

def wall (p q : Letters A) (m n : ℕ) (f g : ∀ r, Word A r → ℝ) :=
  sharp p q (box n \ box m) (boundary p (box n) (box m) (energy f n)) -
    boundary q (box n) (box m) (energy g n)

def variation (p q : Letters A) (f g : ∀ r, Word A r → ℝ) := sharpen p q f - g

def cost (κ D B E δ : ℝ) (k J a n : ℕ) : ℝ :=
  let R := (1+(n:ℝ))^a*δ
  5^(k-1) * (loss κ (box n)^k * (2*3^(2*J)*R^(2*J)) +
    (2*E + ((8*(1+(n:ℝ))^4)^k * ((4*3^J)*D^k*R^J) +
      ((4*3^J)*Real.sqrt B*R^J + E))))

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem energy_sub (p q : Letters A) (f g : ∀ r, Word A r → ℝ) (x : Word A n) :
    energy (variation p q f g) n x = energy (sharpen p q f) n x - energy g n x := by
  simp only [energy,variation,Pi.sub_apply,sum_sub_distrib]

def deviation (p : Letters A) (m n : ℕ) (f : ∀ r, Word A r → ℝ) (x : Word A n) :=
  remainder p (box n) (energy f n) x -
    boundary p (box n) (box m) (energy f n) (project sdiff_subset x)

omit [MeasurableSingletonClass A] in
private theorem split (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (f g : ∀ r, Word A r → ℝ) (m n : ℕ) (x : Word A n) :
    let L := fun x => log (entries p (box n) x)
    let B := boundary p (box n) (box m) (energy f n)
    direction p q (box n) x - wall p q m n f g (project sdiff_subset x) -
        energy (variation p q f g) n x =
      L x - sharp p q (box n) L x +
        (sharp p q (box n) (deviation p m n f) x +
          (sharp p q (box n) (energy f n) x - energy (sharpen p q f) n x +
            (sharp p q (box n) (B ∘ project sdiff_subset) x -
              sharp p q (box n \ box m) B (project sdiff_subset x) - deviation q m n g x))) := by
  intro L B
  rw [direction,Real.log_div (hp _ _).ne' (hq _ _).ne',energy_sub]
  by_cases h : Interior.good p q (box n) x
  · simp only [L,B,wall,deviation,remainder,sharp,Pi.sub_apply,ite_eq_left h,Function.comp_apply]
    ring
  · simp only [L,B,wall,deviation,remainder,sharp,Pi.sub_apply,ite_eq_right h]
    ring

theorem compare (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ)
    (hP : Homogeneous p) (hQ : Homogeneous q) (hd : 0 < d)
    (hf : Decays p (2*k) d D f) (hk : 0 < k) (hJ : 0 < J)
    (hδ : distance (2*J) a p q ≤ δ) {B E : ℝ}
    (hb : (table p (positive hp hκ) (box n \ box m)).mean
      (fun z => |boundary p (box n) (box m) (energy f n) z|^(2*k)) ≤ B)
    (he : (table p (positive hp hκ) (box n)).mean (fun x => |deviation p m n f x|^k) ≤ E)
    (he' : (table q (positive hq hκ) (box n)).mean (fun x => |deviation q m n g x|^k) ≤ E) :
    (table q (positive hq hκ) (box n)).mean (fun x =>
      |direction p q (box n) x - wall p q m n f g (project sdiff_subset x) -
        energy (variation p q f g) n x| ^ k) ≤ cost κ D B E δ k J a n := by
  have h₁ := positive hp hκ
  have h₂ := positive hq hκ
  let L := fun x => log (entries p (box n) x)
  let Y := boundary p (box n) (box m) (energy f n)
  let T := table q h₂ (box n)
  let V := box n \ box m
  let hV : V ⊆ box n := sdiff_subset
  refine (five T hk _
    (fun x => L x - sharp p q (box n) L x) (sharp p q (box n) (deviation p m n f))
    (fun x => sharp p q (box n) (energy f n) x - energy (sharpen p q f) n x)
    (fun x => sharp p q (box n) (Y ∘ project hV) x - sharp p q V Y (project hV x))
    (deviation q m n g) (split h₁ h₂ f g m n)).trans ?_
  have hE := (Interior.sharp_moment h₁ h₂ (box n) hk (deviation p m n f)).trans
    (mul_le_mul_of_nonneg_left he zero_le_two)
  have hS := energy_change hP hQ h₁ h₂ hd hf hk hJ hδ n
  have hδ' := (distance_nonneg (2*J) a p q).trans hδ
  refine mul_le_mul_of_nonneg_left (add_le_add (missing_log hκ hp h₂ hk hJ hδ n)
    (add_le_add hE (add_le_add hS (add_le_add ?_ he')))) (by positivity)
  exact (Interior.sharp_change h₁ h₂ hV hJ hδ hk Y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
