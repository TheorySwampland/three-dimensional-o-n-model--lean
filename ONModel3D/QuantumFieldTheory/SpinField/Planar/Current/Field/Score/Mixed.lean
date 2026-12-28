module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Moment

@[expose] public section

/-! The factorial moments of the total field multiplicity are ordinary
physical powers of the longitudinal field. The calculation also works
with an arbitrary Fourier insertion, including when that insertion
has zero expectation. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current
open FixedCenter.Large.Plane (charge mean_sum re_points)
open LayerBridge.Capacity (mean_const_mul)
open LeeYang (mean)
open Susceptibility.Average (Rotor)
open scoped Classical

variable {V E : Type}

abbrev Mode (V E : Type) := Arrow (E ⊕ V) → ℕ

def arm (E : Type) (i : V × Bool) : Arrow (E ⊕ V) := (.inr i.1,i.2)

theorem arm_inj (E : Type) : Function.Injective (arm (V := V) E) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (congrArg (fun t : Arrow (E ⊕ V) => t.2) h)

variable [Fintype V]

def labels (m : Mode V E) := ∑ i : V × Bool, m (arm E i)

theorem labels_add (m n : Mode V E) : labels (m+n) = labels m + labels n := by
  simp [labels,Finset.sum_add_distrib]

theorem labels_one [DecidableEq V] [DecidableEq E] (i : V × Bool) :
    labels (Pi.single (arm E i) 1) = 1 := by
  rw [labels,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  exact fun _ _ h => Pi.single_eq_of_ne ((arm_inj _).ne h) _

theorem desc (n k : ℕ) : n.descFactorial (k+1) = n * (n-1).descFactorial k := by
  cases n with
  | zero => rw [Nat.zero_descFactorial_succ,zero_mul]
  | succ n => exact Nat.succ_descFactorial_succ n k

variable [Fintype E] (R : Rotor V E)

def lawMass (p : Charge V) := XY.Current.mass (charge R.u R.v) R.rate p

def readPower (p : Charge V) (k : ℕ) :=
  mean R.spin (fun σ => re (p (points V σ)) * R.probe σ ^ k)

def factor (k : ℕ) (m : Mode V E) := ((labels m).descFactorial k:ℝ)

omit [Fintype E] in
theorem factor_nonneg (k : ℕ) (m : Mode V E) : 0 ≤ factor k m := Nat.cast_nonneg _

theorem step (p : Charge V) (k : ℕ) (m : Mode V E) :
    factor (k+1) m * lawMass R p m =
      ∑ i : V × Bool, (((labels m - 1).descFactorial k : ℕ):ℝ) *
        ((m (arm E i):ℝ) * lawMass R p m) := by
  rw [factor,desc,Nat.cast_mul,← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum]
  unfold labels
  ring

theorem shift [DecidableEq V] [DecidableEq E] (p : Charge V) (k : ℕ)
    (ih : ∀ q : Charge V, HasSum (fun m => factor k m * lawMass R q m) (readPower R q k))
    (i : V × Bool) :
    HasSum (fun m : Mode V E => (((labels m - 1).descFactorial k : ℕ):ℝ) *
      ((m (arm E i):ℝ) * lawMass R p m))
      (rate R.rate (arm E i) * readPower R (p * direction (charge R.u R.v) (arm E i)) k) := by
  let f (m : Mode V E) := (((labels m - 1).descFactorial k : ℕ):ℝ) *
    ((m (arm E i):ℝ) * lawMass R p m)
  let l : Mode V E := Pi.single (arm E i) 1
  let g (m : Mode V E) := m+l
  have hi : Function.Injective g := fun _ _ he => add_right_cancel he
  have hz (m) (hm : m ∉ Set.range g) : f m = 0 := by
    have hn : ¬l ≤ m := fun hl => hm ⟨m-l,funext fun a => Nat.sub_add_cancel (hl a)⟩
    unfold f
    rw [← falling_single m (arm E i),falling_zero hn,zero_mul,mul_zero]
  apply (hi.hasSum_iff hz).mp
  refine ((ih _).mul_left (rate R.rate (arm E i))).congr_fun fun m => ?_
  have he := lower_sector (direction (charge R.u R.v)) (rate R.rate) p m l
  rw [show l = Pi.single (arm E i) 1 from rfl,falling_single,ratePower_single,
    monomial_single,pow_one] at he
  simp only [Function.comp_apply,f,g,l,labels_add,labels_one,Nat.add_sub_cancel,
    lawMass,XY.Current.mass,← mul_div_assoc,he,factor]
  ring

theorem splitPower (p : Charge V) (k : ℕ) :
    readPower R p (k+1) =
      ∑ i : V × Bool, rate R.rate (arm E i) *
        readPower R (p * direction (charge R.u R.v) (arm E i)) k := by
  let q (i : V × Bool) := p * direction (charge R.u R.v) (arm E i)
  let F (i : V × Bool) (σ : V → Spin 2) :=
    rate R.rate (arm E i) * (re (q i (points V σ)) * R.probe σ ^ k)
  have hc (i : V × Bool) : Continuous (F i) :=
    (((continuous_re.comp ((q i).continuous.comp (points V).continuous)).mul
      (R.continuous_probe.pow k)).const_mul _)
  unfold readPower
  simp_rw [← mean_const_mul]
  rw [← mean_sum R.continuous_spin hc]
  refine congrArg _ (funext fun σ => ?_)
  rw [Fintype.sum_prod_type,pow_succ',← mul_assoc,Rotor.probe,LeeYang.projection,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  change re (p (points V σ)) * (R.f x * (σ x).val 0) * _ =
    R.f x / 2 * (re (p (points V σ) * points V σ x) * _) +
    R.f x / 2 * (re (p (points V σ) / points V σ x) * _)
  rw [real_mul,real_div,re_points,Rotor.probe,LeeYang.projection]
  ring

theorem power (p : Charge V) (k : ℕ) :
    HasSum (fun m => factor k m * lawMass R p m) (readPower R p k) := by
  induction k generalizing p with
  | zero =>
    simp only [factor,Nat.descFactorial_zero,Nat.cast_one,one_mul,readPower,pow_zero,mul_one,
      ← Rotor.read_spin]
    exact hasSum_mass _ _ _
  | succ k ih =>
    rw [splitPower]
    exact (hasSum_sum (s := Finset.univ) fun i _ => shift R p k ih i).congr_fun
      (fun m => step R p k m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Products of falling factorials transfer to the two numbered
replicas before forming signed combinations. Thus no nonnegativity
is required of the fourth polynomial. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open FixedCenter.Large.Plane (charge)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) (p q : Charge V)

abbrev Numbered (V E : Type) := E ⊕ V → BondTape

def base (u : Numbered V E) := Pair.Tape.numbered (charge R.u R.v) R.rate p q u

def red (u : Numbered V E) : ℝ := labels (readCounts .red u)

def blue (u : Numbered V E) : ℝ := labels (readCounts .blue u)

def fallingPair (k l : ℕ) (u : Numbered V E) :=
  factor k (readCounts .red u) * factor l (readCounts .blue u)

theorem mixed (k l : ℕ) : HasSum (fun u => base R p q u * fallingPair k l u)
    (readPower R p k * readPower R q l) := by
  have h₁ := power R p k
  have h₂ := power R q l
  have hp := h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable
    (fun m => mul_nonneg (factor_nonneg _ _) (mass_nonneg _ R.rate_nonneg _ m))
    (fun m => mul_nonneg (factor_nonneg _ _) (mass_nonneg _ R.rate_nonneg _ m)))
  refine Pair.Tape.hasSum_weighted _ R.rate_nonneg p q
    (fun m n => factor k m * factor l n)
    (fun m n => mul_nonneg (factor_nonneg k m) (factor_nonneg l n)) ?_
  exact hp.congr_fun (fun t => by unfold lawMass; ring)

omit [Fintype E] in
theorem factor_zero (m : Mode V E) : factor 0 m = 1 := by simp [factor]

omit [Fintype E] in
theorem factor_one (m : Mode V E) : factor 1 m = labels m := by
  simp only [factor,Nat.descFactorial_one]

omit [Fintype E] in
theorem factor_succ (m : Mode V E) (k : ℕ) :
    factor (k+1) m = ((labels m:ℝ)-k) * factor k m := by
  unfold factor
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt k (labels m) with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,mul_zero,mul_zero]

def two (a b c d e f : ℝ) := (c*d + a*f - 2*(b*e))/2

def firstValue := readPower R p 1 * readPower R q 0 + readPower R p 0 * readPower R q 1

def secondValue :=
  two (readPower R p 0) (readPower R p 1) (readPower R p 2)
    (readPower R q 0) (readPower R q 1) (readPower R q 2)

def fourthValue :=
  readPower R p 4 * readPower R q 0 + readPower R p 0 * readPower R q 4 -
  4 * (readPower R p 3 * readPower R q 1 + readPower R p 1 * readPower R q 3) +
  6 * (readPower R p 2 * readPower R q 2) + 6 * firstValue R p q

def second (M x : ℝ) := (x^2-M)/2

theorem first_sum : HasSum (fun u => base R p q u * (red u + blue u)) (firstValue R p q) := by
  refine ((mixed R p q 1 0).add (mixed R p q 0 1)).congr_fun ?_
  intro u
  simp only [red,blue,fallingPair,factor_one,factor_zero,mul_one,one_mul,mul_add]

theorem second_sum : HasSum (fun u => base R p q u *
    second (red u + blue u) (red u - blue u)) (secondValue R p q) := by
  have h := (((mixed R p q 2 0).add (mixed R p q 0 2)).sub
    ((mixed R p q 1 1).mul_left 2)).div_const 2
  refine h.congr_fun ?_
  intro u
  simp only [red,blue,fallingPair,show 2 = 1+1 from rfl,factor_succ,factor_zero,
    Nat.cast_one,second]
  ring

theorem fourth_sum : HasSum (fun u => base R p q u *
    fourth (red u + blue u) (red u - blue u)) (fourthValue R p q) := by
  have h := ((((mixed R p q 4 0).add (mixed R p q 0 4)).sub
    (((mixed R p q 3 1).add (mixed R p q 1 3)).mul_left 4)).add
    ((mixed R p q 2 2).mul_left 6)).add ((first_sum R p q).mul_left 6)
  refine h.congr_fun ?_
  intro u
  simp only [red,blue,fallingPair,show 4 = 3+1 from rfl,show 3 = 2+1 from rfl,
    show 2 = 1+1 from rfl,factor_succ,factor_zero,Nat.cast_add,
    Nat.cast_one,fourth]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end
