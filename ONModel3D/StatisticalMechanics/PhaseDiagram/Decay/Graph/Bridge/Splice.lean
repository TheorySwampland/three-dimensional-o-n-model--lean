module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Law

/-! Cuts and reversed splicing of designated bridges, traceaxis/active.md (5) and
reconnect/transverse.md. Bridges may be read in any order and from either end. The time at
a site cuts a bridge into two bridges which end there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading act mix)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N} {k : ℕ}
  (g : Bridge.Graph I E)

/-- The bridges may be listed in any order. -/
theorem bridges_perm (f h : Fin k → I → ℝ) (σ : Equiv.Perm (Fin k)) {A : (Fin k → I → ℝ) → ℝ≥0∞}
    (hA : Measurable A) :
    ∫⁻ T, A (fun l => T (σ l)) ∂bridges g i j f h =
      ∫⁻ T, A T ∂bridges g i j (fun l => f (σ l)) fun l => h (σ l) := by
  have hm : Measurable fun T : Fin k → I → ℝ => fun l => T (σ l) :=
    measurable_pi_iff.mpr fun l => measurable_pi_apply (σ l)
  have hp : MeasurePreserving (fun T : Fin k → I → ℝ => fun l => T (σ l)) (free g f h)
      (free g (fun l => f (σ l)) fun l => h (σ l)) := by
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : (fun T : Fin k → I → ℝ => fun l => T (σ l)) ⁻¹' univ.pi s =
        univ.pi fun l => s (σ.symm l) := by
      ext T
      simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun h l => by simpa using h (σ.symm l), fun h l => by simpa using h (σ l)⟩
    rw [he, free, Measure.pi_pi, ← Equiv.prod_comp σ]
    simp
  have hd : Measurable fun T : Fin k → I → ℝ => density g i j (total T) * A T :=
    ((measurable_density g i j).comp (measurable_total (I := I) k)).mul hA
  have hs : Measurable fun T : Fin k → I → ℝ => A fun l => T (σ l) := hA.comp hm
  rw [lintegral_bridges g _ _ hs, lintegral_bridges g _ _ hA, ← hp.lintegral_comp hd]
  refine lintegral_congr fun T => ?_
  have ht : total (fun l => T (σ l)) = total T := Equiv.sum_comp σ T
  change _ = density g i j (total fun l => T (σ l)) * _
  rw [ht]

/-- The ends of every bridge may be exchanged. -/
theorem bridges_swap {f h f' h' : Fin k → I → ℝ}
    (hs : ∀ l, f' l = f l ∧ h' l = h l ∨ f' l = h l ∧ h' l = f l) :
    bridges g i j f' h' = bridges g i j f h := by
  have he : free g f' h' = free g f h := by
    refine congrArg Measure.pi (funext fun l => ?_)
    rcases hs l with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, raw_swap]
  rw [bridges, bridges, he]

/-- The ends of the bridges after the first one is cut at `x`. -/
def cutStart (f h : Fin (k + 1) → I → ℝ) : Fin (k + 2) → I → ℝ :=
  Fin.cons (f 0) (Fin.cons (h 0) (Fin.tail f))

/-- The other ends of the bridges after the first one is cut at `x`. -/
def cutFinish (h : Fin (k + 1) → I → ℝ) (x : I) : Fin (k + 2) → I → ℝ :=
  Fin.cons (Pi.single x 1) (Fin.cons (Pi.single x 1) (Fin.tail h))

/-- The time of the first bridge at `x` is the measure of its cuts there. The two parts are
bridges from the old ends to `x`, and the old time is the sum of the two new ones. -/
theorem bridges_cut (f h : Fin (k + 1) → I → ℝ) (x : I)
    {A : (I → ℝ) × (Fin k → I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) * A (T 0, Fin.tail T) ∂bridges g i j f h =
      ∫⁻ T, A (T 0 + T 1, Fin.tail (Fin.tail T))
        ∂bridges g i j (cutStart f h) (cutFinish h x) := by
  have ht : Measurable fun T : Fin (k + 1) → I → ℝ => Fin.tail T :=
    measurable_pi_iff.mpr fun l => measurable_pi_apply l.succ
  have ht' : Measurable fun T : Fin (k + 2) → I → ℝ => Fin.tail T :=
    measurable_pi_iff.mpr fun l => measurable_pi_apply l.succ
  have hd := measurable_density g i j
  let D (p : (I → ℝ) × (Fin k → I → ℝ)) : ℝ≥0∞ := density g i j (p.1 + total p.2) * A p
  have hD : Measurable D := (hd.comp (measurable_fst.add
    ((measurable_total k).comp measurable_snd))).mul hA
  let S (t : I → ℝ) : ℝ≥0∞ := ∫⁻ T, D (t, T) ∂free g (Fin.tail f) (Fin.tail h)
  have hS : Measurable S := hD.lintegral_prod_right'
  have hx : Measurable fun T : Fin (k + 1) → I → ℝ => ENNReal.ofReal (T 0 x) :=
    ((measurable_pi_apply x).comp (measurable_pi_apply 0)).ennreal_ofReal
  have hl₀ : Measurable fun T : Fin (k + 1) → I → ℝ =>
      ENNReal.ofReal (T 0 x) * A (T 0, Fin.tail T) :=
    hx.mul (hA.comp ((measurable_pi_apply 0).prodMk ht))
  have hl : Measurable fun T : Fin (k + 1) → I → ℝ =>
      density g i j (total T) * (ENNReal.ofReal (T 0 x) * A (T 0, Fin.tail T)) :=
    (hd.comp (measurable_total (k + 1))).mul hl₀
  have hr₀ : Measurable fun T : Fin (k + 2) → I → ℝ => A (T 0 + T 1, Fin.tail (Fin.tail T)) :=
    hA.comp (((measurable_pi_apply 0).add (measurable_pi_apply 1)).prodMk (ht.comp ht'))
  have hr : Measurable fun T : Fin (k + 2) → I → ℝ =>
      density g i j (total T) * A (T 0 + T 1, Fin.tail (Fin.tail T)) :=
    (hd.comp (measurable_total (k + 2))).mul hr₀
  rw [lintegral_bridges g f h hl₀, lintegral_bridges g _ _ hr₀, lintegral_free g f h hl,
    lintegral_free g _ _ hr]
  have h₁ (t : I → ℝ) : ∫⁻ T, density g i j (total (Fin.cons t T : Fin (k + 1) → I → ℝ)) *
      (ENNReal.ofReal ((Fin.cons t T : Fin (k + 1) → I → ℝ) 0 x) *
        A ((Fin.cons t T : Fin (k + 1) → I → ℝ) 0, Fin.tail (Fin.cons t T : Fin (k + 1) → I → ℝ)))
          ∂free g (Fin.tail f) (Fin.tail h) = ENNReal.ofReal (t x) * S t := by
    have ha : Measurable fun T : Fin k → I → ℝ => D (t, T) :=
      hD.comp (measurable_const.prodMk measurable_id)
    change _ = _ * ∫⁻ T, D (t, T) ∂free g (Fin.tail f) (Fin.tail h)
    rw [← lintegral_const_mul _ ha]
    refine lintegral_congr fun T => ?_
    rw [Fin.cons_zero, Fin.tail_cons, total_cons, mul_left_comm]
  simp only [h₁]
  rw [raw_cut g (f 0) (h 0) x hS]
  refine lintegral_congr fun t => ?_
  have hc : Measurable fun T : Fin (k + 1) → I → ℝ =>
      density g i j (total (Fin.cons t T : Fin (k + 2) → I → ℝ)) *
        A ((Fin.cons t T : Fin (k + 2) → I → ℝ) 0 + (Fin.cons t T : Fin (k + 2) → I → ℝ) 1,
          Fin.tail (Fin.tail (Fin.cons t T : Fin (k + 2) → I → ℝ))) :=
    hr.comp (measurable_cons.comp (measurable_const.prodMk measurable_id))
  refine Eq.symm ((lintegral_free g _ _ hc).trans (lintegral_congr fun s => ?_))
  have he (T : Fin k → I → ℝ) :
      density g i j (total (Fin.cons t (Fin.cons s T : Fin (k + 1) → I → ℝ) :
        Fin (k + 2) → I → ℝ)) * A (t + s, T) = D (t + s, T) := by
    rw [total_cons, total_cons, ← add_assoc]
  by_cases hb : t + s ∈ below 1
  · rw [indicator_of_mem hb]
    exact lintegral_congr he
  · rw [indicator_of_notMem hb]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [free_nonneg g (Fin.tail f) (Fin.tail h)] with T hT
    refine (he T).trans ?_
    have h₀ : 0 ≤ total T := Finset.sum_nonneg fun l _ => hT l
    have hn : t + s + total T ∉ below 1 := fun hs : ∀ y, (t + s + total T) y < 1 =>
      hb fun y => (le_add_of_nonneg_right (h₀ y)).trans_lt (hs y)
    change density g i j (t + s + total T) * _ = 0
    rw [density, indicator_of_notMem hn, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
