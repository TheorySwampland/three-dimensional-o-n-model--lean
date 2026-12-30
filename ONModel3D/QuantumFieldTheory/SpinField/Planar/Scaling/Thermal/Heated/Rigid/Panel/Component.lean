module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! Invert the component expansion with a dipole in the outer reading.
The trace over its two real coordinates keeps precisely the two
opposite orientations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open Detect (Row)
open Heat (cosine)
open Heat.Sign (coefficient charge)
open Reheat.Reconstruction (expansion)

variable {β : ℝ} {ν : Collision.State} {m : ℕ}

private theorem trace (b c : Bool) (s : Fin m → Bool) (i : Fin m → Fin 2) :
    (∑ j : Fin 2, coefficient (Fin.cons b (Fin.cons c s)) (Fin.cons j (Fin.cons j i))) =
      if b = c then 0 else 2 * coefficient s i := by
  simp only [Fin.sum_univ_two,Heat.Sign.coefficient,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  cases b <;> cases c <;> simp [Heat.Sign.phase] <;> ring

private theorem sum_head (f : (Fin (m+1) → Bool) → ℝ) :
    (∑ s, f s) = ∑ t : Fin m → Bool, ∑ b : Bool, f (Fin.cons b t) := by
  have h := Equiv.sum_comp (Fin.consEquiv (n := m) (fun _ => Bool)) f
  rw [← h,Fintype.sum_prod_type,sum_comm]
  rfl

private theorem sum_two (f : (Fin (m+2) → Bool) → ℝ) :
    (∑ s, f s) = ∑ t : Fin m → Bool, ∑ c : Bool, ∑ b : Bool, f (Fin.cons b (Fin.cons c t)) := by
  rw [sum_head,sum_head]

private theorem spin_dot (ν : Collision.State) (u v : Site) (i : Fin m → Fin 2)
    (x : Fin m → Site) :
    (∫ σ, (∏ j, (σ (x j)).val (i j)) * cosine (dipole u v) σ ∂ν.toMeasure) =
      ∑ j : Fin 2, spinMoment ν (Fin.cons j (Fin.cons j i) : Fin (m+2) → Fin 2) (Fin.cons u (Fin.cons v x)) := by
  let y : Fin (m+2) → Site := Fin.cons u (Fin.cons v x)
  let l : Fin 2 → Fin (m+2) → Fin 2 := fun j => Fin.cons j (Fin.cons j i)
  let X := fun (j : Fin 2) (σ : SpinConfiguration 2) => ∏ a, (σ (y a)).val (l j a)
  have hi (j) : Integrable (X j) ν.toMeasure :=
    (continuous_spinProduct (N := 2) (l j) y).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Eq.trans ?_ (integral_finsetSum _ fun j _ => hi j)
  apply integral_congr_ae
  filter_upwards with σ
  have hd : cosine (dipole u v) σ = ∑ j : Fin 2, (σ u).val j * (σ v).val j :=
    (Heat.Kernel.realPair_eq (u,v) σ).symm.trans (Heat.Kernel.dot (u,v) σ)
  rw [hd,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

private theorem trace_pair (hν : Row β ν) (u v : Site) (i : Fin m → Fin 2)
    (x : Fin m → Site) (s : Fin m → Bool) :
    (∑ c : Bool, ∑ b : Bool,
      (∑ j : Fin 2, coefficient (Fin.cons b (Fin.cons c s)) (Fin.cons j (Fin.cons j i))) *
        readCharge ν (charge (Fin.cons b (Fin.cons c s)) (Fin.cons u (Fin.cons v x)))) =
      4 * (coefficient s i * ∫ σ, cosine (charge s x) σ * cosine (dipole u v) σ ∂ν.toMeasure) := by
  let y : Fin (m+2) → Site := Fin.cons u (Fin.cons v x)
  have h₁ : charge (Fin.cons true (Fin.cons false s)) y = dipole u v * charge s x :=
    Heat.Sign.charge_positive s y
  have h₂ : charge (Fin.cons false (Fin.cons true s)) y = charge s x / dipole u v :=
    Heat.Sign.charge_negative s y
  rw [(expect_reader hν 0).cosines]
  simp only [Fintype.sum_bool,trace,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
    zero_mul,zero_add,add_zero]
  rw [h₁,h₂,mul_comm (dipole u v),read_cosine,read_cosine]
  ring

private theorem inserted (hν : Row β ν) (u v : Site) (i : Fin m → Fin 2) (x : Fin m → Site) :
    (2:ℝ)^m * (∫ σ, (∏ j, (σ (x j)).val (i j)) * cosine (dipole u v) σ ∂ν.toMeasure) =
      ∑ s, coefficient s i * ∫ σ, cosine (charge s x) σ * cosine (dipole u v) σ ∂ν.toMeasure := by
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [← mul_assoc,show (4:ℝ) * 2^m = 2^(m+2) by ring,spin_dot,mul_sum,mul_sum]
  refine Eq.trans (sum_congr rfl fun j _ => expansion ha
    (Fin.cons j (Fin.cons j i) : Fin (m+2) → Fin 2) (Fin.cons u (Fin.cons v x))) ?_
  rw [sum_comm,sum_two]
  refine sum_congr rfl fun s _ => ?_
  simp only [← sum_mul]
  exact trace_pair hν u v i x s

theorem spin_outer (hν : Row β ν) (u v : Site) (i : Fin m → Fin 2) (x : Fin m → Site) :
    (2:ℝ)^m * outer ν (dipole u v) (fun σ => ∏ j, (σ (x j)).val (i j)) =
      ∑ s, coefficient s i * outer ν (dipole u v) (cosine (charge s x)) := by
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  change (2:ℝ)^m * ((∫ σ, (∏ j, (σ (x j)).val (i j)) * cosine (dipole u v) σ ∂ν.toMeasure) /
    readCharge ν (dipole u v) - spinMoment ν i x) = _
  rw [mul_sub,← mul_div_assoc,inserted hν,expansion ha,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [outer,mul_sub,mul_div_assoc,read_cosine ν (charge s x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
