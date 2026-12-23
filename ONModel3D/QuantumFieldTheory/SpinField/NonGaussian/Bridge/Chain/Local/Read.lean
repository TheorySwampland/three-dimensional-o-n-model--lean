module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Spell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Mixed

/-! The masses at a site of the lattice stage as windowed readings in the free box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Prediction Projection Sector Site
open Harmonic (Label)
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open scoped Topology ComplexConjugate
variable {P : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)} {M B : ℝ} {L n : ℕ}
  {Λ : Finset Site} {A π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ}

/-- Marks and legs smeared against a leg at the site: a negative double and a positive leg. -/
def sideLabels : Fin 2 ⊕ Unit → Label := Sum.elim ![.doubleMinus,.plus] fun _ => .plus

/-- One smeared double against a double of the opposite sign at the site. -/
def ringLabels : Unit ⊕ Unit → Label := Sum.elim (fun _ => .doublePlus) fun _ => .doubleMinus

/-- One smeared double and two smeared legs. -/
def headLabels : Fin 3 ⊕ Empty → Label := Sum.elim ![.doubleMinus,.plus,.plus] Empty.elim

theorem sum_cons {I : Type} [Fintype I] {k : ℕ} (f : (Fin (k+1) → I) → ℝ) :
    ∑ x, f x = ∑ i, ∑ x : Fin k → I, f (Fin.cons i x) := by
  rw [← (Fin.consEquiv fun _ => I).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem sum_none {I : Type} [Fintype I] (f : (Fin 0 → I) → ℝ) : ∑ x, f x = f ![] := by
  rw [Fintype.sum_unique]; rfl

section Count
variable {I : Type} [DecidableEq I] (i i' j j' x : I)

theorem leg_counts : pos armLabel (Sum.elim (fun _ => i) fun _ => x) = 0+Pi.single i 1+0 ∧
    neg armLabel (Sum.elim (fun _ => i) fun _ => x) = 0+legsAt x 1 := by
  constructor
  · simp [pos,armLabel,up]
  · simp [neg,armLabel,down,up,Label.flip,legsAt_one]

theorem side_counts : pos sideLabels (Sum.elim ![i,j] fun _ => x) = 0+Pi.single j 1+legsAt x 1 ∧
    neg sideLabels (Sum.elim ![i,j] fun _ => x) = 0+(0+Occupation.double i) := by
  constructor
  · simp [pos,sideLabels,up,Fin.sum_univ_two,Fintype.sum_sum_type,legsAt_one]
  · simp [neg,sideLabels,down,up,Label.flip,Fin.sum_univ_two,Fintype.sum_sum_type,Occupation.double,Occupation.unit]
    ring

theorem pair_counts : pos crossLabel (Sum.elim ![i,j] fun _ => x) = 0+Pi.single j 1+Pi.single i 1+0 ∧
    neg crossLabel (Sum.elim ![i,j] fun _ => x) = 0+legsAt x 2 := by
  constructor
  · simp [pos,crossLabel,up,Fin.sum_univ_two,Fintype.sum_sum_type]; abel
  · simp [neg,crossLabel,down,up,Label.flip,Fin.sum_univ_two,Fintype.sum_sum_type,legsAt_two]; ring

theorem ring_counts : pos ringLabels (Sum.elim (fun _ => i) fun _ => x) = 0+(0+Occupation.double i) ∧
    neg ringLabels (Sum.elim (fun _ => i) fun _ => x) = 0+legsAt x 2 := by
  constructor
  · simp [pos,ringLabels,up,Occupation.double,Occupation.unit]; ring
  · simp [neg,ringLabels,down,up,Label.flip,legsAt_two]; ring

theorem mixed_counts : pos mixedLabel (Sum.elim ![i,j,j'] fun _ => x) = 0+Pi.single j 1+(0+Occupation.double i) ∧
    neg mixedLabel (Sum.elim ![i,j,j'] fun _ => x) = 0+Pi.single j' 1+legsAt x 2 := by
  constructor
  · simp [pos,mixedLabel,up,Fin.sum_univ_three,Fintype.sum_sum_type,Occupation.double,Occupation.unit]; ring
  · simp [neg,mixedLabel,down,up,Label.flip,Fin.sum_univ_three,Fintype.sum_sum_type,legsAt_two]; ring

theorem triple_counts : pos tripleLabel (Sum.elim ![i,i',j,j'] fun _ => x) =
      0+(0+Occupation.double i'+Occupation.double i) ∧
    neg tripleLabel (Sum.elim ![i,i',j,j'] fun _ => x) = 0+Pi.single j' 1+Pi.single j 1+legsAt x 2 := by
  constructor
  · simp [pos,tripleLabel,up,Fin.sum_univ_four,Fintype.sum_sum_type,Occupation.double,Occupation.unit]; ring
  · simp [neg,tripleLabel,down,up,Label.flip,Fin.sum_univ_four,Fintype.sum_sum_type,legsAt_two]; ring

theorem head_counts : pos headLabels (Sum.elim ![i,j,j'] Empty.elim) = 0+Pi.single j' 1+Pi.single j 1+0 ∧
    neg headLabels (Sum.elim ![i,j,j'] Empty.elim) = 0+(0+Occupation.double i) := by
  constructor
  · simp [pos,headLabels,up,Fin.sum_univ_three,Fintype.sum_sum_type]; abel
  · simp [neg,headLabels,down,up,Label.flip,Fin.sum_univ_three,Fintype.sum_sum_type,Occupation.double,Occupation.unit]; ring
end Count

variable (hν : IsFreeBoundaryState betaChi ν) (hw : Windows A π a ψ M L) (h : Room ν A π B n Λ) (x : ↥Λ)

local notation "G" => freeGraph betaChi_pos.le Λ

theorem read_leg (p : P) : (stage hν hw h).legMass x ((stage hν hw h).leg p) =
    reading Λ ν n (fun _ : Unit => a p) armLabel (fun _ => x)/Harmonic.norm ν (2^n) (armLabel ∘ Sum.inr) := by
  let S := stage hν hw h
  have hl := S.leg_nonneg p
  have h₁ := spin_sum S x (ψ := 0) (b := 0) hl le_rfl le_rfl 1 0 0 1
  simp only [pow_one,pow_zero,mul_one] at h₁
  have hn : Harmonic.norm ν (2^n) (armLabel ∘ Sum.inr) = Real.sqrt (axial ν (2^n)) := by
    simp [Harmonic.norm,Harmonic.scale,armLabel,Label.unit]
  rw [← S.spin_leg x hl,h₁,hn,div_eq_inv_mul]
  refine congrArg ((Real.sqrt (axial ν (2^n)))⁻¹*·) ?_
  simp only [singles,doubles]
  rw [reading,← (Equiv.funUnique Unit ↥Λ).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (leg_counts i x).1.symm (leg_counts i x).2.symm)

theorem read_side (k : ℕ) (p : P) : (stage hν hw h).armMass x ((stage hν hw h).mark k) ((stage hν hw h).leg p) =
    reading Λ ν n ![ψ k,a p] sideLabels (fun _ => x)/Harmonic.norm ν (2^n) (sideLabels ∘ Sum.inr)/2 := by
  let S := stage hν hw h
  have hl := S.leg_nonneg p
  have hm := S.mark_nonneg k
  have h₁ := spin_sum S x (a := 0) le_rfl hm hl 0 1 1 1
  simp only [pow_one,pow_zero,one_mul] at h₁
  have hn : Harmonic.norm ν (2^n) (sideLabels ∘ Sum.inr) = Real.sqrt (axial ν (2^n)) := by
    simp [Harmonic.norm,Harmonic.scale,sideLabels,Label.unit]
  rw [← S.spin_arm x hm hl,h₁,hn,div_eq_inv_mul (reading ..),mul_div_assoc]
  refine congrArg ((Real.sqrt (axial ν (2^n)))⁻¹*·) (congrArg (·/2) ?_)
  simp only [singles,doubles]
  rw [reading]
  simp only [sum_cons,sum_none]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residual_comm,Fin.prod_univ_two,← mul_assoc]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (side_counts i j x).1.symm (side_counts i j x).2.symm)

theorem read_pair (p : P) : (stage hν hw h).legLeg x ((stage hν hw h).leg p) ((stage hν hw h).leg p) =
    reading Λ ν n ![a p,a p] crossLabel (fun _ => x)/Harmonic.norm ν (2^n) (crossLabel ∘ Sum.inr)/2 := by
  let S := stage hν hw h
  have hl := S.leg_nonneg p
  have h₁ := spin_sum S x (ψ := 0) (b := 0) hl le_rfl le_rfl 2 0 0 2
  simp only [pow_zero,mul_one] at h₁
  have hn : Harmonic.norm ν (2^n) (crossLabel ∘ Sum.inr) = amplitude ν (2^n) := by
    simp [Harmonic.norm,Harmonic.scale,crossLabel,Label.unit]
  rw [← S.spin_pair x hl hl]
  simp only [← sq]
  rw [h₁,hn,div_eq_inv_mul (reading ..),mul_div_assoc]
  refine congrArg ((amplitude ν (2^n))⁻¹*·) (congrArg (·/2) ?_)
  simp only [singles,doubles]
  rw [reading]
  simp only [sum_cons,sum_none]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two,← mul_assoc]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (pair_counts i j x).1.symm (pair_counts i j x).2.symm)

theorem read_mixed (k : ℕ) (p q : P) : (stage hν hw h).spin (fun z => conj ((stage hν hw h).here x z)^2*
      (planar ((stage hν hw h).leg p) 1 z*(charge ((stage hν hw h).mark k) z*conj (planar ((stage hν hw h).leg q) 1 z)))) =
    reading Λ ν n ![ψ k,a p,a q] mixedLabel fun _ => x := by
  let S := stage hν hw h
  have h₁ := spin_sum S x (S.leg_nonneg p) (S.mark_nonneg k) (S.leg_nonneg q) 1 1 1 2
  simp only [pow_one] at h₁
  rw [h₁]
  simp only [singles,doubles]
  rw [reading]
  simp only [sum_cons,sum_none,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Fin.prod_univ_three,← mul_assoc,← mul_assoc,mul_comm (S.leg p j)]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (mixed_counts i j j' x).1.symm (mixed_counts i j j' x).2.symm)

theorem read_ring (k : ℕ) : (stage hν hw h).spin (fun z => conj ((stage hν hw h).here x z)^2*
      charge ((stage hν hw h).mark k) z) = reading Λ ν n (fun _ : Unit => ψ k) ringLabels fun _ => x := by
  let S := stage hν hw h
  have h₁ := spin_sum S x (a := 0) (b := 0) le_rfl (S.mark_nonneg k) le_rfl 0 0 1 2
  simp only [pow_one,pow_zero,one_mul,mul_one] at h₁
  rw [h₁]
  simp only [singles,doubles]
  rw [reading,← (Equiv.funUnique Unit ↥Λ).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (ring_counts i x).1.symm (ring_counts i x).2.symm)

theorem read_free (p q : P) : (stage hν hw h).spin (fun z => planar ((stage hν hw h).leg p) 1 z*
      conj (planar ((stage hν hw h).leg q) 1 z)) = legBox Λ ν n (a p) (a q) := by
  let S := stage hν hw h
  obtain ⟨x⟩ : Nonempty S.I := S.inhabited
  have h₁ := spin_sum S x (ψ := 0) (S.leg_nonneg p) le_rfl (S.leg_nonneg q) 1 1 0 0
  simp only [pow_one,pow_zero,one_mul] at h₁
  rw [h₁,legBox]
  simp only [singles,doubles]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (·*·) rfl (Finset.sum_congr rfl fun j _ => congrArg₂ (·*·) rfl ?_)
  rw [show (0+Pi.single i 1+0 : S.I → ℕ) = Pi.single i 1 by rw [zero_add,add_zero],
    show (0+Pi.single j 1+legsAt x 0 : S.I → ℕ) = Pi.single j 1 by rw [zero_add]; exact add_zero _]
  exact residual_single ..

theorem read_triple (k : ℕ) (p : P) : (stage hν hw h).spin (fun z => conj ((stage hν hw h).here x z)^2*
      (charge ((stage hν hw h).mark k) z^2*conj (planar ((stage hν hw h).leg p) 1 z)^2)) =
    reading Λ ν n ![ψ k,ψ k,a p,a p] tripleLabel fun _ => x := by
  let S := stage hν hw h
  have h₁ := spin_sum S x (a := 0) le_rfl (S.mark_nonneg k) (S.leg_nonneg p) 0 2 2 2
  simp only [pow_zero,one_mul] at h₁
  rw [h₁]
  simp only [singles,doubles]
  rw [reading]
  simp only [sum_cons,sum_none,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun j' _ => ?_
  rw [Fin.prod_univ_four,← mul_assoc,← mul_assoc,← mul_assoc]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (triple_counts i i' j j' x).1.symm
    (triple_counts i i' j j' x).2.symm)

theorem read_head (k : ℕ) (p : P) : (stage hν hw h).spin (fun z => charge ((stage hν hw h).mark k) z*
      conj (planar ((stage hν hw h).leg p) 1 z)^2) = reading Λ ν n ![ψ k,a p,a p] headLabels Empty.elim := by
  let S := stage hν hw h
  obtain ⟨x⟩ : Nonempty S.I := S.inhabited
  have h₁ := spin_sum S x (a := 0) le_rfl (S.mark_nonneg k) (S.leg_nonneg p) 0 2 1 0
  simp only [pow_one,pow_zero,one_mul] at h₁
  rw [h₁]
  simp only [singles,doubles]
  rw [reading]
  simp only [sum_cons,sum_none,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [residual_comm,Fin.prod_univ_three,← mul_assoc,← mul_assoc]
  exact congrArg₂ (·*·) rfl (congrArg₂ (residual G 1) (head_counts i j j').1.symm (head_counts i j j').2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
