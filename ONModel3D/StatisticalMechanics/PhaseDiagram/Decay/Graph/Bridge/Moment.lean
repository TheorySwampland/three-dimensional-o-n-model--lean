module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Through
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Time

/-! The mixed moments of the times of all bridges at one site, reconnect/pin.md (3), (4),
with a positive integer exponent for every bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open Product (table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix measurable_Z measurable_act act_scale)
open Duration Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  (g : Bridge.Graph I E) {F : Reading I} {q : I → ℝ} (o : I)

omit [Fintype I] [DecidableEq I] in
/-- The ends of all bridges in one list. -/
def pairs : (k : ℕ) → (Fin k → I → ℝ) → (Fin k → I → ℝ) → List (I → ℝ)
  | 0, _, _ => []
  | k + 1, f, h => f 0 :: h 0 :: pairs k (Fin.tail f) (Fin.tail h)

omit [Fintype I] [DecidableEq I] in
theorem length_pairs (k : ℕ) (f h : Fin k → I → ℝ) : (pairs k f h).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairs, List.length_cons, ih]; ring

omit [Fintype I] [DecidableEq I] in
theorem coe_pairs (k : ℕ) (f h : Fin k → I → ℝ) :
    (pairs k f h : Multiset (I → ℝ)) = ends f + ends h := by
  induction k with
  | zero => simp [pairs, ends]
  | succ k ih =>
    rw [ends_cons, ends_cons, pairs, ← Multiset.cons_coe, ← Multiset.cons_coe, ih,
      Multiset.cons_add, Multiset.add_cons]

/-- Powers of the times at `o` of independent bridges, with a reading of the radii left. -/
theorem free_powers (k : ℕ) (f h : Fin k → I → ℝ) (p : Fin k → ℕ) (hF : Measurable F)
    (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) :
    ∫⁻ T, (∏ l, ENNReal.ofReal (T l o) ^ (p l + 1)) *
        (below q).indicator (fun t => F (q - t)) (total T) ∂free g f h =
      (∏ l, ((p l + 1).factorial : ℝ≥0∞)) *
        through g o (pairs k f h ++ List.replicate (∑ l, p l) (Pi.single o 1)) F q := by
  induction k generalizing q with
  | zero =>
    have hj := joint_free g f h hF hq hQ
    simpa [through, pairs, joint] using hj.symm
  | succ k ih =>
    have hm (n : ℕ) (q : I → ℝ) (p : Fin n → ℕ) : Measurable fun T : Fin n → I → ℝ =>
        (∏ l, ENNReal.ofReal (T l o) ^ (p l + 1)) *
          (below q).indicator (fun t => F (q - t)) (total T) :=
      (Finset.measurable_fun_prod _ fun l _ => (((measurable_pi_apply o).comp
        (measurable_pi_apply l)).ennreal_ofReal).pow_const _).mul
        ((measurable_read hF q).comp (measurable_total n))
    let L := pairs k (Fin.tail f) (Fin.tail h) ++
      List.replicate (∑ l, Fin.tail p l) (Pi.single o 1)
    let c : ℝ≥0∞ := ∏ l, ((Fin.tail p l + 1).factorial : ℝ≥0∞)
    have hL := measurable_through g o L hF
    let S : Reading I := fun s => ENNReal.ofReal (q o - s o) ^ (p 0 + 1) * (c * through g o L F s)
    have hS : Measurable S := ((measurable_const.sub
      (measurable_pi_apply o)).ennreal_ofReal.pow_const _).mul (hL.const_mul c)
    rw [lintegral_free g f h (hm (k + 1) q p)]
    have hs : ∫⁻ t, ∫⁻ T, (∏ l, ENNReal.ofReal ((Fin.cons t T : Fin (k + 1) → I → ℝ) l o) ^
        (p l + 1)) * (below q).indicator (fun t => F (q - t))
          (total (Fin.cons t T : Fin (k + 1) → I → ℝ))
            ∂free g (Fin.tail f) (Fin.tail h) ∂raw g (f 0) (h 0) =
        act (mix g (f 0) (h 0)) S q := by
      rw [act_raw g _ _ hS hq hQ]
      refine lintegral_congr_ae ?_
      filter_upwards [raw_nonneg g (f 0) (h 0)] with t ht
      by_cases hb : t ∈ below q
      · rw [indicator_of_mem hb]
        change _ = ENNReal.ofReal (q o - (q o - t o)) ^ (p 0 + 1) * (c * _)
        rw [sub_sub_cancel, ← ih (q := q - t) (Fin.tail f) (Fin.tail h) (Fin.tail p)
          (fun x => sub_pos.mpr (hb x)) ((sub_le_self _ ht).trans hQ),
          ← lintegral_const_mul _ (hm k (q - t) (Fin.tail p))]
        refine lintegral_congr fun T => ?_
        have hx : total T ∈ below (q - t) ↔ t + total T ∈ below q :=
          forall_congr' fun x => lt_sub_iff_add_lt'
        have he : (below q).indicator (fun t => F (q - t)) (t + total T) =
            (below (q - t)).indicator (fun s => F (q - t - s)) (total T) := by
          by_cases hT : total T ∈ below (q - t)
          · rw [indicator_of_mem hT, indicator_of_mem (hx.mp hT), sub_sub]
          · rw [indicator_of_notMem hT, indicator_of_notMem (mt hx.mpr hT)]
        rw [total_cons, he, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_assoc]
      · rw [indicator_of_notMem hb]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [free_nonneg g (Fin.tail f) (Fin.tail h)] with T hT
        have h₀ : 0 ≤ total T := Finset.sum_nonneg fun l _ => hT l
        have hn : t + total T ∉ below q := fun hs : ∀ x, (t + total T) x < q x =>
          hb fun x => (le_add_of_nonneg_right (h₀ x)).trans_lt (hs x)
        rw [total_cons, indicator_of_notMem hn, mul_zero]
    rw [hs, power_through g o (f 0) (h 0) (p 0) (hL.const_mul c) fun x => (hq x).le,
      through_scale g o _ hL, ← through_append, Fin.prod_univ_succ, ← mul_assoc]
    refine congrArg (_ * ·) (congrFun (through_perm g o ?_ hF) q)
    rw [Fin.sum_univ_succ, List.replicate_add]
    change List.Perm (f 0 :: h 0 :: (List.replicate (p 0) (Pi.single o 1) ++ L))
      (f 0 :: h 0 :: (pairs k (Fin.tail f) (Fin.tail h) ++ (List.replicate (p 0) (Pi.single o 1) ++
        List.replicate (∑ l, Fin.tail p l) (Pi.single o 1))))
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The mixed moments of the times at `o`, up to the mass of the bridges cut there. -/
theorem bridges_powers (hij : i ≠ j) (k : ℕ) (f h : Fin k → I → ℝ) (p : Fin k → ℕ) :
    (∏ s ∈ Finset.range (∑ l, p l), ENNReal.ofReal (half N + (2 * k : ℕ) + s)) *
        ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) ∂bridges g i j f h =
      (∏ l, ((p l + 1).factorial : ℝ≥0∞)) *
        (through g o (pairs k f h) (vacancy g i j) 1 / vacancy g i j 1) := by
  have hv := measurable_vacancy g i j
  have hA : Measurable fun T : Fin k → I → ℝ => ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) :=
    Finset.measurable_fun_prod _ fun l _ => (((measurable_pi_apply o).comp
      (measurable_pi_apply l)).ennreal_ofReal).pow_const _
  have hm : Measurable fun T : Fin k → I → ℝ => (∏ l, ENNReal.ofReal (T l o) ^ (p l + 1)) *
      (below 1).indicator (fun t => vacancy g i j (1 - t)) (total T) :=
    hA.mul ((measurable_read hv 1).comp (measurable_total k))
  have he : ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) ∂bridges g i j f h =
      (∏ l, ((p l + 1).factorial : ℝ≥0∞)) * through g o (pairs k f h ++
        List.replicate (∑ l, p l) (Pi.single o 1)) (vacancy g i j) 1 / vacancy g i j 1 := by
    rw [← free_powers g o k f h p hv (q := 1) (fun _ => one_pos) le_rfl, div_eq_mul_inv,
      ← lintegral_mul_const _ hm, lintegral_bridges g f h hA]
    refine lintegral_congr fun T => ?_
    rw [density]
    by_cases hT : total T ∈ below 1
    · rw [indicator_of_mem hT, indicator_of_mem hT, div_eq_mul_inv]
      ring
    · rw [indicator_of_notMem hT, indicator_of_notMem hT, mul_zero, zero_mul, zero_mul]
  have hl := through_loops (i := i) (j := j) g o hij (pairs k f h) (∑ l, p l)
  rw [length_pairs] at hl
  rw [he, ← hl, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The mass of the bridges cut at `o` is a table with all negative labels there. -/
theorem through_table {u v : E → I} {J : E → ℝ} (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (k : ℕ)
    {f h : Fin k → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) :
    through (graph u v J hJ) o (pairs k f h) (vacancy (graph u v J hJ) i j) 1 /
        vacancy (graph u v J hJ) i j 1 =
      ENNReal.ofReal (table u v J i j (ends f + ends h)
        (Multiset.replicate (2 * k) (Pi.single o 1)) / (2 * k).factorial) := by
  let g := graph u v J hJ
  let L := pairs k f h
  have hL : ends L.get = ends f + ends h := by rw [ends, List.ofFn_get, coe_pairs]
  have hx : (0 : I → ℝ) ≤ Pi.single o 1 := Pi.single_nonneg.mpr zero_le_one
  have hn : ∀ l, 0 ≤ L.get l := fun l => by
    have hm : L.get l ∈ ends f + ends h := by
      rw [← coe_pairs]
      exact Multiset.mem_coe.mpr (List.get_mem _ _)
    exact (Multiset.mem_add.mp hm).elim (ends_nonneg hf _) (ends_nonneg hh _)
  have hb := bridges_mass (u := u) (v := v) hij hJ hn hx
  have hr := bridges_read (i := i) (j := j) g L.get (fun _ => Pi.single o 1) (B := fun _ => 1)
    measurable_const (measurable_vacancy g i j) fun r _ => one_mul _
  rw [lintegral_one, hb, joint_through g o, List.ofFn_get, hL, length_pairs] at hr
  exact hr.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
