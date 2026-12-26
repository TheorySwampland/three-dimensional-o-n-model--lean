module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Odd

/-! An auxiliary squared magnetic coordinate may be dropped from any word,
including a word with both single and double labels. Use the two free legs of
`Selector.Circle.square_split` before taking the trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Selector.Circle (mom mom_colours legs null_dot square_split)

/-- The trace of the two free legs is bounded by `N` times their common real component. -/
theorem trace_square {I E κ : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype κ] [LinearOrder κ]
    {u v : E → I} {J : E → ℝ} (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : κ → Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) (x : κ → I) (s : Finset κ) (y : I) :
    (mom u v J (legs (fun k => Circle.null i (f k)) x s) 1).re ≤
      N * (mom u v J (Circle.leg (Circle.null i 0) y *
        (Circle.leg (Circle.null i 0) y * legs (fun k => Circle.null i (f k)) x s)) 1).re := by
  have hN : (2 : ℝ) ≤ N := by
    have h1 := Fin.val_ne_of_ne h
    exact_mod_cast (show 2 ≤ N.val by omega)
  have h0 : Circle.null i (0 : Fin N → ℝ) = Pi.single i 1 := by
    funext a
    by_cases ha : a = i <;> simp [Circle.null,ha]
  have he (k : κ) : (Pi.single i 1 : Fin N → ℂ) ⬝ᵥ Circle.null i (f k) = 1 := by
    simp [single_dotProduct,Circle.null]
  obtain ⟨A,B,_,hB,hQ⟩ := square_split (u := u) (v := v) h hJ
    (r := fun k l => skew i (f k) (f l)) (fun k l => (skew_bounds (hf k) (hf l)).1)
      (fun k l => null_dot i (f k) (f l)) he x s y
  have h1 : (mom u v J (Circle.leg (Circle.null i 0) y * (Circle.leg (Circle.null i 0) y *
      legs (fun k => Circle.null i (f k)) x s)) 1).re = A + ∑ k ∈ s, ∑ l ∈ s.erase k, B k l := by
    rw [hQ,h0]
    simp only [he,one_mul,single_dotProduct,Pi.single_eq_same]
    norm_cast
  have h2 (a : Fin N) : mom u v J (Circle.leg (Pi.single a 1) y ^ 2 *
      legs (fun k => Circle.null i (f k)) x s) 1 =
        mom u v J (Circle.leg (Pi.single a 1) y * (Circle.leg (Pi.single a 1) y *
          legs (fun k => Circle.null i (f k)) x s)) 1 := by rw [sq,mul_assoc]
  rw [h1,mom_colours _ y]
  simp only [h2,hQ,single_dotProduct,one_mul,Pi.single_eq_same]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have h3 : ∑ k ∈ s, ∑ a : Fin N, ∑ l ∈ s.erase k, Circle.null i (f k) a * Circle.null i (f l) a * (B k l : ℂ) =
      ((∑ k ∈ s, ∑ l ∈ s.erase k, skew i (f k) (f l) * B k l : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul,← null_dot,dotProduct]
  rw [h3,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.add_re,
    Complex.ofReal_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re,mul_add]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
    ((skew_bounds (hf k) (hf l)).2.trans hN) (hB k hk l hl)

variable {n R : ℕ} {o : Fin n} {D : Finset (Fin n)} {f : Fin n → Fin N → ℝ}

theorem read_drop (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (h0 : f o = 0) (ho : o ∉ D) (x : Fin n → Site) :
    (Circle.read ν (fun k => Circle.null i (f k)) x (Circle.others o) D).re ≤
      N * (Circle.read ν (fun k => Circle.null i (f k)) x Finset.univ (insert o D)).re := by
  refine le_of_tendsto_of_tendsto (Circle.tendsto_pack h hij f x (Circle.others o) D)
    ((Circle.tendsto_pack h hij f x Finset.univ (insert o D)).const_mul _) (.of_forall fun m => ?_)
  let X (l) := dyadicProjection m (x l)
  let W := fun k => Circle.null i (f k)
  have hp (s D : Finset (Fin n)) : Circle.tour_pack h i j m f x s D =
      (mom Prod.fst (torusTarget (dyadicProjection m)) (fun _ => β)
        (legs W X s * legs W X D) 1).re := by
    rw [Circle.mom_pack hij (Circle.strength h m) (w := W) (fun k l => null_dot i (f k) (f l)),
      Complex.ofReal_re]
    rfl
  have hs := trace_square (κ := Fin n ×ₗ Bool) (u := Prod.fst) (v := torusTarget (dyadicProjection m))
    hij (Circle.strength h m) (f := fun q => f (ofLex q).1) (fun _ => hf _)
    (fun q => X (ofLex q).1) (Circle.seats (Circle.others o) D) (X o)
  have hl : legs (fun q : Fin n ×ₗ Bool => Circle.null i (f (ofLex q).1)) (fun q => X (ofLex q).1)
      (Circle.seats (Circle.others o) D) = legs W X (Circle.others o) * legs W X D :=
    Circle.prod_seats _ _ fun k => Circle.leg (W k) (X k)
  have hw : Circle.leg (Circle.null i 0) (X o) * (Circle.leg (Circle.null i 0) (X o) *
      (legs W X (Circle.others o) * legs W X D)) =
      legs W X Finset.univ * legs W X (insert o D) := by
    rw [← h0,legs,legs,legs,legs,Finset.prod_insert ho,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
    unfold W Circle.others
    ring
  rw [hl,hw] at hs
  beta_reduce
  rw [hp,hp]
  exact hs

theorem word_drop (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (h0 : f o = 0) (ho : o ∉ D) (x : Fin n → Site) :
    Circle.word i j ν R f x (Circle.others o) D ≤
      N * (double i j ν R * Circle.word i j ν R f x Finset.univ (insert o D)) := by
  have he : Finset.univ \ insert o D = Circle.others o \ D := by
    ext l
    simp [Circle.others]
  have hd := Growth.double_pos h hij R
  rw [Circle.word,Circle.word,Finset.card_insert_of_notMem ho,he,pow_succ,
    ← mul_assoc _ (double i j ν R ^ D.card),← mul_div_assoc,mul_comm (double i j ν R) _,mul_div_mul_right _ _ hd.ne',
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (read_drop h hij hf h0 ho x) (by positivity)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
