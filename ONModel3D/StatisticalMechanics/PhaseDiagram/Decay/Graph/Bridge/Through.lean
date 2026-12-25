module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Pin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Mean

/-! Chains that all end at one site, reconnect/pin.md. The factors of additional chains
from the site to itself are those of a Dirichlet law, and powers of the time of one bridge
at the site are chains of this kind. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix measurable_Z measurable_act act_comm act_scale act_add)
open Duration Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  (g : Bridge.Graph I E) {F H : Reading I} {q r : I → ℝ} (o : I)

/-- The chains from the windows of a list to the site `o`. -/
def through (L : List (I → ℝ)) (F : Reading I) : Reading I :=
  L.foldr (fun w F => act (mix g w (Pi.single o 1)) F) F

theorem through_cons (w : I → ℝ) (L : List (I → ℝ)) (F : Reading I) :
    through g o (w :: L) F = act (mix g w (Pi.single o 1)) (through g o L F) := rfl

theorem through_append (L M : List (I → ℝ)) (F : Reading I) :
    through g o (L ++ M) F = through g o L (through g o M F) := List.foldr_append

theorem measurable_through (L : List (I → ℝ)) (hF : Measurable F) :
    Measurable (through g o L F) := by
  induction L with
  | nil => exact hF
  | cons w L ih => exact measurable_act _ ih

theorem through_perm {L M : List (I → ℝ)} (h : L.Perm M) (hF : Measurable F) :
    through g o L F = through g o M F := by
  induction h with
  | nil => rfl
  | cons w _ ih => rw [through_cons, through_cons, ih]
  | swap w v L => exact act_comm _ _ (measurable_through g o L hF)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem through_congr (L : List (I → ℝ)) (hq : 0 ≤ q) (hm : ∀ r, 0 ≤ r → r ≤ q → F r = H r) :
    through g o L F q = through g o L H q := by
  induction L generalizing q with
  | nil => exact hm q hq le_rfl
  | cons w L ih =>
    exact Bridge.Chain.Marks.congr _ hq fun r hr hl => ih hr fun s hs ht => hm s hs (ht.trans hl)

theorem through_scale (L : List (I → ℝ)) (hF : Measurable F) (c : ℝ≥0∞) :
    through g o L (fun r => c * F r) = fun r => c * through g o L F r := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    funext q
    rw [through_cons, ih, act_scale _ (measurable_through g o L hF)]
    rfl

theorem through_blend {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (I → V)) [SFinite μ] {φ : (I → V) → ℝ≥0∞} (hφ : Measurable φ) (hF : Measurable F)
    (L : List (I → ℝ)) : through g o L (blend μ φ F) = blend μ φ (through g o L F) := by
  induction L with
  | nil => rfl
  | cons w L ih => rw [through_cons, ih, act_blend μ _ hφ (measurable_through g o L hF)]; rfl

theorem joint_through (k : ℕ) (f : Fin k → I → ℝ) (F : Reading I) :
    joint g k f (fun _ => Pi.single o 1) F = through g o (List.ofFn f) F := by
  induction k with
  | zero => simp [joint, through]
  | succ k ih =>
    rw [List.ofFn_succ, through_cons, joint]
    exact congrArg (act _) (ih (Fin.tail f))

/-- The squared radius at `o` before the chains is the one after them and their times. -/
theorem through_square (L : List (I → ℝ)) (hF : Measurable F) (hq : 0 ≤ q) :
    ENNReal.ofReal (q o) * through g o L F q =
      through g o L (fun s => ENNReal.ofReal (s o) * F s) q +
        (L.length : ℝ≥0∞) * through g o L (act (mix g (Pi.single o 1) (Pi.single o 1)) F) q := by
  let C : Reading I → Reading I := act (mix g (Pi.single o 1) (Pi.single o 1))
  induction L generalizing q with
  | nil => simp [through]
  | cons w L ih =>
    have hL := measurable_through g o L hF
    have hx : Measurable fun s : I → ℝ => ENNReal.ofReal (s o) * F s :=
      (measurable_pi_apply o).ennreal_ofReal.mul hF
    have hC : C (through g o L F) = through g o L (C F) := by
      have hp := through_perm g o (List.perm_append_comm (l₁ := [Pi.single o 1]) (l₂ := L)) hF
      rwa [through_append, through_append] at hp
    rw [through_cons, square_act g w (Pi.single o 1) o hL hq,
      Bridge.Chain.Marks.congr _ hq fun s hs _ => ih hs,
      act_add _ (measurable_through g o L hx), act_scale _
        (measurable_through g o L (measurable_act _ hF)),
      Bridge.Chain.Site.mix_flip g (Pi.single o 1) w (measurable_act _ hL)]
    change _ + (L.length : ℝ≥0∞) * _ + act (mix g w (Pi.single o 1)) (C (through g o L F)) q = _
    rw [hC, List.length_cons]
    change act _ (through g o L _) q + _ * act _ (through g o L (C F)) q +
      act _ (through g o L (C F)) q = act _ (through g o L _) q + _ * act _ (through g o L (C F)) q
    push_cast
    ring

/-- One further chain from `o` to itself. -/
theorem through_loop (h : i ≠ j) (L : List (I → ℝ)) :
    ENNReal.ofReal (half N + L.length) *
        through g o (L ++ [Pi.single o 1]) (vacancy g i j) 1 =
      through g o L (vacancy g i j) 1 := by
  have hv := measurable_vacancy g i j
  have hs := through_square g o L hv (q := 1) zero_le_one
  have hc : (fun s : I → ℝ => ENNReal.ofReal (s o) * vacancy g i j s) = fun s =>
      ENNReal.ofReal (half N) * act (mix g (Pi.single o 1) (Pi.single o 1)) (vacancy g i j) s :=
    funext fun s => (act_vacancy g o h).symm
  rw [hc, through_scale g o L (measurable_act _ hv), Pi.one_apply, ENNReal.ofReal_one,
    one_mul] at hs
  rw [hs, through_append, ENNReal.ofReal_add (half_pos N).le (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, add_mul]
  rfl

/-- The factors of `n` further chains from `o` to itself. -/
theorem through_loops (h : i ≠ j) (L : List (I → ℝ)) (n : ℕ) :
    (∏ s ∈ Finset.range n, ENNReal.ofReal (half N + L.length + s)) *
        through g o (L ++ List.replicate n (Pi.single o 1)) (vacancy g i j) 1 =
      through g o L (vacancy g i j) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := through_loop g o h (L ++ List.replicate n (Pi.single o 1))
    rw [List.length_append, List.length_replicate, Nat.cast_add, ← add_assoc] at hl
    rw [Finset.prod_range_succ, List.replicate_succ', ← List.append_assoc, mul_assoc, hl, ih]

theorem cuts_through (h : I → ℝ) (hF : Measurable F) (n : ℕ) :
    cuts g (Pi.single o 1) h F n (Pi.single o 1) =
      through g o (List.replicate n (Pi.single o 1) ++ [h]) F := by
  induction n with
  | zero => exact Bridge.Chain.Site.mix_flip g _ _ hF
  | succ n ih =>
    funext q
    rw [List.replicate_succ, List.cons_append, through_cons, ← ih]
    change ∑ x, _ = _
    rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun x _ hx => by
      rw [Pi.single_eq_of_ne hx, ENNReal.coe_zero, zero_mul], Pi.single_eq_same,
      ENNReal.coe_one, one_mul]

/-- A power of the time of one bridge at `o`. -/
theorem power_through (f h : I → ℝ) (p : ℕ) (hF : Measurable F) (hq : 0 ≤ q) :
    act (mix g f h) (fun s => ENNReal.ofReal (q o - s o) ^ (p + 1) * F s) q =
      ((p + 1).factorial : ℝ≥0∞) *
        through g o (f :: h :: List.replicate p (Pi.single o 1)) F q := by
  have he (s : I → ℝ) : elapsed (Pi.single o 1) q s = ENNReal.ofReal (q o - s o) := by
    change ∑ x, ((Pi.single o 1 : I → ℝ≥0) x : ℝ≥0∞) * ENNReal.ofReal (q x - s x) = _
    rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun x _ hx => by
      rw [Pi.single_eq_of_ne hx, ENNReal.coe_zero, zero_mul], Pi.single_eq_same,
      ENNReal.coe_one, one_mul]
  have hp := cuts_power g (Pi.single o 1) h hF (p + 1) 0 f hq
  simp only [he, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at hp
  refine hp.trans (congrArg (_ * ·) ?_)
  have hm := measurable_through g o (List.replicate p (Pi.single o 1) ++ [h]) hF
  change ∑ x, _ = _
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun x _ hx => by
    rw [Pi.single_eq_of_ne hx, ENNReal.coe_zero, zero_mul], Pi.single_eq_same,
    ENNReal.coe_one, one_mul, cuts_through g o h hF, Bridge.Chain.Site.mix_flip g _ _ hm, through_cons]
  exact congrFun (congrArg (act _) (through_perm g o
    (List.perm_append_comm (l₁ := List.replicate p (Pi.single o 1)) (l₂ := [h])) hF)) q

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
