module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Splice

/-! The mean time of a bridge and the alternating cuts of the first bridge,
traceaxis/active.md (5) and reconnect/transverse.md. The mean time at a site is half the
table with a negative double label there, and even powers of a weighted time are at most
the table with alternating double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Chain.Marks.congr Chain.Marks.below)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix bare mix_apply measurable_act)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut
open MvPolynomial (X C)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N} {k : ℕ}
  {u v : E → I} {J : E → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

omit [DecidableEq I] in
/-- The empty table has mean one at all radii. -/
theorem level_unit (q : I → ℝ) : level u v J i j q (fun _ => 1) 0 0 = 1 := by
  have hz := (LeeYang.partition_pos (continuous_exchange (u := u) (v := v)
    (J := dim u v J q) N)).ne'
  simp only [level, mean, labels, Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.one_re,
    one_mul]
  exact div_self hz

/-- The mass of the bridges that end in one window. -/
theorem bridges_mass (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : Fin k → I → ℝ} (hf : ∀ l, 0 ≤ f l)
    {W : I → ℝ} (hW : 0 ≤ W) :
    bridges (graph u v J hJ) i j f (fun _ => W) univ =
      ENNReal.ofReal (table u v J i j (ends f) (Multiset.replicate k W) / k.factorial) := by
  have h := bridges_eq (u := u) (v := v) (G := fun _ => 1) f hij hJ continuous_const
    (fun _ => zero_le_one) hf hW
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  simp only [level_unit, ENNReal.ofReal_one, lintegral_one, mul_one] at h
  change _ = ENNReal.ofReal (table u v J i j (ends f) (Multiset.replicate k W)) at h
  rw [ENNReal.ofReal_div_of_pos hk, ← h, ENNReal.ofReal_natCast, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      (ENNReal.natCast_ne_top _)]

/-- The mean time of one bridge, traceaxis/active.md (5). -/
theorem bridge_time (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f h : I → ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h)
    (x : I) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) ∂bridges (graph u v J hJ) i j (fun _ : Fin 1 => f) (fun _ => h) =
      ENNReal.ofReal (table u v J i j {f, h} {Pi.single x 1, Pi.single x 1} / 2) := by
  have hc := bridges_cut (i := i) (j := j) (graph u v J hJ) (fun _ : Fin 1 => f) (fun _ => h) x
    (A := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_one] at hc
  have hs : cutFinish (fun _ : Fin 1 => h) x = fun _ => Pi.single x 1 := by
    funext l
    refine Fin.cases rfl (fun l => ?_) l
    exact Fin.cases rfl (fun l => l.elim0) l
  have hp : ∀ l, 0 ≤ cutStart (fun _ : Fin 1 => f) (fun _ => h) l := fun l => by
    refine Fin.cases hf (fun l => ?_) l
    exact Fin.cases hh (fun l => l.elim0) l
  have hx : (0 : I → ℝ) ≤ Pi.single x 1 := Pi.single_nonneg.mpr zero_le_one
  rw [hc, hs, bridges_mass hij hJ hp hx]
  have he : ends (cutStart (fun _ : Fin 1 => f) (fun _ => h)) = {f, h} := by
    simp only [ends, cutStart, List.ofFn_succ, List.ofFn_zero, Fin.cons_zero, Fin.cons_succ]
    rfl
  rw [he, Nat.factorial_two]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem cutStart_nonneg {f h : Fin (k + 1) → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) :
    ∀ l, 0 ≤ cutStart f h l := fun l => by
  refine Fin.cases (hf 0) (fun l => ?_) l
  exact Fin.cases (hh 0) (fun l => hf l.succ) l

omit [Fintype I] in
theorem cutFinish_nonneg {h : Fin (k + 1) → I → ℝ} (hh : ∀ l, 0 ≤ h l) (x : I) :
    ∀ l, 0 ≤ cutFinish h x l := fun l => by
  have hx : (0 : I → ℝ) ≤ Pi.single x 1 := Pi.single_nonneg.mpr zero_le_one
  refine Fin.cases hx (fun l => ?_) l
  exact Fin.cases hx (fun l => hh l.succ) l

/-- The mean time of the first of several bridges in the presence of the remaining model. -/
theorem bridges_time_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    {f h : Fin (k + 1) → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (x : I) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) * ENNReal.ofReal (level u v J i j (1 - total T) G P M)
        ∂bridges (graph u v J hJ) i j f h ≤
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends (cutStart f h) + P) (ends (cutFinish h x) + M) σ).re *
          G fun x => (spinProj i j (σ x)).val) := by
  let g := graph u v J hJ
  let F := blend (flat I i j) (tilt g G) (Duration.Cut.value g (tablet P M))
  let B : Reading I := fun r => F r / vacancy g i j r
  have hB : Measurable B := (measurable_blend _ (measurable_tilt g hG)
    (measurable_value g _)).div (measurable_vacancy g i j)
  have he (r : I → ℝ) (hr : ∀ x, 0 < r x) : ENNReal.ofReal (level u v J i j r G P M) = B r := by
    change _ = blend _ _ _ r / _
    rw [← level_vacancy hij hJ hr hG h₀ hP hM, ENNReal.mul_div_cancel_right
      (vacancy_ne_zero hij hJ hr) (vacancy_ne_top hij hJ hr)]
  let A (p : (I → ℝ) × (Fin k → I → ℝ)) : ℝ≥0∞ := B (1 - (p.1 + total p.2))
  have hA : Measurable A := hB.comp (measurable_const.sub (measurable_fst.add
    ((measurable_total k).comp measurable_snd)))
  have hl : ∫⁻ T, ENNReal.ofReal (T 0 x) * ENNReal.ofReal (level u v J i j (1 - total T) G P M)
      ∂bridges g i j f h = ∫⁻ T, ENNReal.ofReal (T 0 x) * A (T 0, Fin.tail T)
        ∂bridges g i j f h := by
    refine lintegral_congr_ae ?_
    filter_upwards [bridges_support (i := i) (j := j) g f h] with T hT
    have ht : T 0 + total (Fin.tail T) = total T := by
      rw [← total_cons, Fin.cons_self_tail]
    change _ = _ * B (1 - (T 0 + total (Fin.tail T)))
    rw [ht, he (1 - total T) fun x => sub_pos.mpr (hT.2 x)]
  rw [hl, bridges_cut g f h x hA]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (bridges_le _ _ hij hJ hG h₀
    (cutStart_nonneg hf hh) (cutFinish_nonneg hh x) hP hM)
  filter_upwards [bridges_support (i := i) (j := j) g (cutStart f h) (cutFinish h x)] with T hT
  have ht : T 0 + T 1 + total (Fin.tail (Fin.tail T)) = total T := by
    conv_rhs => rw [← Fin.cons_self_tail T, total_cons, ← Fin.cons_self_tail (Fin.tail T),
      total_cons, ← add_assoc]
    rfl
  change B (1 - (T 0 + T 1 + total (Fin.tail (Fin.tail T)))) = _
  rw [ht, he (1 - total T) fun x => sub_pos.mpr (hT.2 x)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
