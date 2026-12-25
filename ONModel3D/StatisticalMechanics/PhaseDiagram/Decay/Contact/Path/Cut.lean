module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Commute

/-! Whole chains commute with each other, and the squared radius left at `x`
cuts them at `x`, traceaxis/active.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {f : (I → ℝ) → ℂ} {q : I → ℝ}

omit [Fintype I] in
theorem rest_ite (a : I) (p : Prop) [Decidable p] (f : (I → ℝ) → ℂ) (q : I → ℝ) :
    rest a (if p then f else fun _ => 0) q = if p then rest a f q else 0 := by
  split_ifs
  exacts [rfl, carry_zero _ a a q]

omit [Fintype I] in
theorem carry_ite (a b : I) (p : Prop) [Decidable p] (f : (I → ℝ) → ℂ) (q : I → ℝ) :
    carry g a b (if p then f else fun _ => 0) q = if p then carry g a b f q else 0 := by
  split_ifs
  exacts [rfl, carry_zero _ a b q]

/-- A linear operator on the tables applied to the first-step equation. -/
private theorem push (L : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ)
    (hc : ∀ {f h : (I → ℝ) → ℂ}, (∀ q, Inside q → f q = h q) → ∀ q, L f q = L h q)
    (ha : ∀ {f h : (I → ℝ) → ℂ}, Good f → Good h → ∀ q, L (fun r => f r + h r) q = L f q + L h q)
    (hm : ∀ (c : ℂ) (f : (I → ℝ) → ℂ) (q), L (fun r => c * f r) q = c * L f q)
    (hf : Good f) (a b : I) (q : I → ℝ) :
    L (carry g a b f) q = (if a = b then L (rest a f) q else 0) +
      ∑ c, (g.jump a c : ℂ) * L (rest a (carry g c b f)) q := by
  have hz (q : I → ℝ) : L (fun _ => 0) q = 0 := by
    simpa using hm 0 (fun _ => 0) q
  have hs (s : Finset I) (q : I → ℝ) :
      L (fun r => ∑ c ∈ s, (g.jump a c : ℂ) * rest a (carry g c b f) r) q =
        ∑ c ∈ s, (g.jump a c : ℂ) * L (rest a (carry g c b f)) q := by
    induction s using Finset.induction_on with
    | empty => simpa using hz q
    | insert c s hcs ih =>
      simp only [Finset.sum_insert hcs]
      rw [ha (((hf.carry g c b).rest a).smul _)
        (Good.sum s fun c => ((hf.carry g c b).rest a).smul _), hm, ih]
  rw [hc (h := fun r => (if a = b then rest a f else fun _ => 0) r +
    ∑ c, (g.jump a c : ℂ) * rest a (carry g c b f) r) fun r hr => by
      rw [carry_step g a b hr hf]; split_ifs <;> rfl,
    ha ((hf.rest a).ite _) (Good.sum _ fun c => ((hf.carry g c b).rest a).smul _), hs]
  congr 1
  split_ifs
  exacts [rfl, hz q]

private theorem collapse (a d : I) (f : (I → ℝ) → ℂ) (q : I → ℝ) :
    ∑ b, carry g a b (if b = d then f else fun _ => 0) q = carry g a d f q := by
  simp only [carry_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rest_carry (a c d : I) (hf : Good f) (hq : Inside q) :
    rest a (carry g c d f) q = carry g c d (rest a f) q := by
  rw [solve g (F := fun c => rest a (carry g c d f))
    (T := fun c => if c = d then rest a f else fun _ => 0)
    (fun c => (hf.carry g c d).rest a) (fun c => (hf.rest a).ite _) (fun c q hq => ?_) c hq,
    collapse]
  rw [push g (rest a) (fun h => rest_congr a h) (rest_add a) (rest_smul a) hf, rest_ite]
  congr 1
  · split_ifs
    exacts [rest_comm a c hf hq, rfl]
  · exact Finset.sum_congr rfl fun e _ => by rw [rest_comm a c (hf.carry g e d) hq]

/-- Two chains may be integrated in either order. -/
theorem carry_comm (a b c d : I) (hf : Good f) (hq : Inside q) :
    carry g a b (carry g c d f) q = carry g c d (carry g a b f) q := by
  symm
  rw [solve g (F := fun a => carry g c d (carry g a b f))
    (T := fun a => if a = b then carry g c d f else fun _ => 0)
    (fun a => (hf.carry g a b).carry g c d) (fun a => (hf.carry g c d).ite _)
    (fun a q hq => ?_) a hq, collapse]
  rw [push g (carry g c d) (fun h => carry_congr g c d h) (carry_add g c d) (carry_smul g c d) hf,
    rest_ite]
  congr 1
  · split_ifs
    exacts [(rest_carry g a c d hf hq).symm, rfl]
  · exact Finset.sum_congr rfl fun e _ => by rw [rest_carry g a c d (hf.carry g e b) hq]

/-- The squared radius left at `x` cuts a chain at `x`. -/
theorem carry_scale (x a b : I) (hf : Good f) (hq : Inside q) :
    scale x (carry g a b f) q =
      carry g a b (scale x f) q + carry g a x (carry g x b f) q := by
  rw [solve g (F := fun a => scale x (carry g a b f))
    (T := fun a q => (if a = b then scale x f else fun _ => 0) q +
      (if a = x then carry g x b f else fun _ => 0) q)
    (fun a => (hf.carry g a b).scale x)
    (fun a => ((hf.scale x).ite _).add ((hf.carry g x b).ite _)) (fun a q hq => ?_) a hq]
  · rw [Finset.sum_congr rfl fun c _ => carry_add g a c ((hf.scale x).ite _)
      ((hf.carry g x b).ite _) q, Finset.sum_add_distrib, collapse, collapse]
  rw [rest_add a ((hf.scale x).ite _) ((hf.carry g x b).ite _), rest_ite, rest_ite,
    Finset.sum_congr rfl fun c _ => show (g.jump a c : ℂ) * rest a (scale x (carry g c b f)) q =
      (g.jump a c : ℂ) * (scale x (rest a (carry g c b f)) q) - (g.jump a c : ℂ) *
        (if a = x then rest x (rest x (carry g c b f)) q else 0) by
      rw [scale_rest x a (hf.carry g c b) hq]; ring,
    Finset.sum_sub_distrib]
  have hs : scale x (carry g a b f) q = (if a = b then scale x (rest a f) q else 0) +
      ∑ c, (g.jump a c : ℂ) * scale x (rest a (carry g c b f)) q := by
    simp only [scale]
    rw [carry_step g a b hq hf, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun c _ => by ring
  rw [hs, scale_rest x a hf hq]
  by_cases h : a = x
  · subst h
    simp only [ite_true]
    rw [push g (rest a) (fun h => rest_congr a h) (rest_add a) (rest_smul a) hf a b q]
    split_ifs <;> ring
  · simp only [ite_eq_right h, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
