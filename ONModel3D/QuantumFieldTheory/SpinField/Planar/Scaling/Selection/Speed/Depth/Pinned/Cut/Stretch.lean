module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Vanish
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second lateral differences of the logarithmic densities. When a set
grows by one period in a lateral direction, both ends keep their shape.
Cutting twice leaves only the middle parts, up to small readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement (Invariant)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t i j : Fin 3} {c d : ℤ} {K K' : Finset Site}

/-- The long set K' and the short set K have equal lower ends, and upper
ends that differ by the period s. -/
structure Stretch (j : Fin 3) (s : ℕ) (c d : ℤ) (K K' : Finset Site) : Prop where
  lower : low j d K' = low j d K
  upper : high j (c+s) K' = move (Pi.single j (s:ℤ)) (high j c K)

/-- The middle of a stretched set, once with and once without the period. -/
@[expose] def middle (j : Fin 3) (s : ℕ) (c d : ℤ) (b : Bool) (K : Finset Site) : Finset Site :=
  low j (d+s) (high j (if b then c else c+s) K)

theorem middle_subset (j : Fin 3) (s : ℕ) (c d : ℤ) (b : Bool) (K : Finset Site) : middle j s c d b K ⊆ K :=
  (low_subset ..).trans (high_subset ..)

theorem Boxes.middle {n : ℕ} (h : Boxes n K) (j : Fin 3) (s : ℕ) (c d : ℤ) (b : Bool) : Boxes n (middle j s c d b K) :=
  (h.high ..).low ..

private theorem swap_low (i j : Fin 3) (c d : ℤ) (K : Finset Site) : low i c (low j d K) = low j d (low i c K) := by
  ext x; simp only [mem_low]; tauto

private theorem swap_high (i j : Fin 3) (c d : ℤ) (K : Finset Site) : high i c (high j d K) = high j d (high i c K) := by
  ext x; simp only [mem_high]; tauto

private theorem swap_mixed (i j : Fin 3) (c d : ℤ) (K : Finset Site) : low i d (high j c K) = high j c (low i d K) := by
  ext x; simp only [mem_low,mem_high]; tauto

private theorem mem_shift {v x : Site} : x ∈ move v K ↔ x-v ∈ K := by
  rw [← mem_move v (x-v),add_sub_cancel]

private theorem move_low (hij : i ≠ j) (d : ℤ) (K : Finset Site) :
    move (Pi.single j (s:ℤ)) (low i d K) = low i d (move (Pi.single j (s:ℤ)) K) := by
  ext x
  simp only [mem_shift,mem_low,Pi.sub_apply,Pi.single_eq_of_ne hij,sub_zero]

private theorem move_high (hij : i ≠ j) (d : ℤ) (K : Finset Site) :
    move (Pi.single j (s:ℤ)) (high i d K) = high i d (move (Pi.single j (s:ℤ)) K) := by
  ext x
  simp only [mem_shift,mem_high,Pi.sub_apply,Pi.single_eq_of_ne hij,sub_zero]

theorem Stretch.low (h : Stretch j s c d K K') (hij : i ≠ j) (e : ℤ) : Stretch j s c d (low i e K) (low i e K') := by
  refine ⟨?_,?_⟩
  · rw [swap_low,h.lower,swap_low]
  · rw [← swap_mixed,h.upper,← swap_mixed,move_low hij]

theorem Stretch.high (h : Stretch j s c d K K') (hij : i ≠ j) (e : ℤ) : Stretch j s c d (high i e K) (high i e K') := by
  refine ⟨?_,?_⟩
  · rw [swap_mixed,h.lower,swap_mixed]
  · rw [swap_high,h.upper,swap_high,move_high hij]

theorem slit_small (hν : IsFreeBoundaryState betaChi ν) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (K : Finset Site) (j : Fin 3) (c d : ℤ), Boxes 200 K → K ⊆ box (M*s) →
      c+(s/4 : ℕ) ≤ d → ∀ t : Fin 3, Small ν t s C (slit ν j c d K) := by
  obtain ⟨B,hB,h⟩ := slit_grows hν (8*M)
  obtain ⟨C,hC,h'⟩ := grows_small hν hB hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h',eventually_ge_atTop 8] with s hs hs₁ K j c d hK hb hc t
  refine hs _ ((slit_reads ν j c d K).mono (by exact_mod_cast hb)) (slit_invariant hν j c d K)
    (h (s/4) (by omega) K j c d hK (hb.trans (Critical.Cut.box_subset ?_)) hc) t
  calc
    M*s ≤ M*(8*(s/4)) := Nat.mul_le_mul_left M (by omega)
    _ = 8*M*(s/4) := by ring

/-- One direction: the difference is that of the middles. -/
theorem stretch_small (hν : IsFreeBoundaryState betaChi ν) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (K K' : Finset Site) (j : Fin 3) (c d : ℤ) (t : Fin 3), j = t+1 ∨ j = t+2 →
      Stretch j s c d K K' → Boxes 200 K → Boxes 200 K' → K ⊆ box (M*s) → K' ⊆ box (M*s) → c+(s/4 : ℕ) ≤ d →
      Small ν t s C ((loglaw ν K' - loglaw ν K) -
        (loglaw ν (middle j s c d true K') - loglaw ν (middle j s c d false K'))) := by
  obtain ⟨C,hC,h⟩ := slit_small hν hM
  refine ⟨1+C+C+C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with s hs hs₁ K K' j c d t hj hK h₁ h₂ h₃ h₄ hc
  let v : Site := Pi.single j (s:ℤ)
  let U := high j c K
  have p₀ : Small ν t s 1 ((loglaw ν U).comp (Slab.move v) - loglaw ν U) :=
    translate_small hν (loglaw_reads ν U) (loglaw_invariant hν U) hs₁ one_pos (by rcases hj with rfl | rfl; exacts [.inl rfl,.inr rfl])
  have p₁ := hs K' j c d h₂ h₄ hc t
  have p₂ := hs (high j c K') j (c+s) (d+s) (h₂.high j c) ((high_subset ..).trans h₄) (by omega) t
  have p₃ := hs K j c d h₁ h₃ hc t
  have e₁ : low j d (high j c K') = low j d (high j c K) := by rw [swap_mixed,swap_mixed,hK.lower]
  have e₂ : high j (c+s) (high j c K') = high j (c+s) K' := by
    ext x
    simp only [mem_high]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have key : (loglaw ν K' - loglaw ν K) - (loglaw ν (middle j s c d true K') - loglaw ν (middle j s c d false K')) =
      ((loglaw ν U).comp (Slab.move v) - loglaw ν U) + slit ν j c d K' + slit ν j (c+s) (d+s) (high j c K') - slit ν j c d K := by
    rw [loglaw_move hν,← hK.upper]
    simp only [slit,e₁,e₂,hK.lower,middle,ite_true,Bool.false_eq_true,ite_false,U]
    abel
  rw [key]
  exact ((p₀.add p₁).add p₂).sub p₃

/-- Two directions: only the four middles of the largest set remain. -/
theorem second_small (hν : IsFreeBoundaryState betaChi ν) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ (F : Bool → Bool → Finset Site) (c d : ℤ) (t : Fin 3),
      (∀ b, Stretch (t+1) s c d (F false b) (F true b)) → (∀ a, Stretch (t+2) s c d (F a false) (F a true)) →
      (∀ a b, Boxes 200 (F a b)) → (∀ a b, F a b ⊆ box (M*s)) → c+(s/4 : ℕ) ≤ d →
      Small ν t s C ((loglaw ν (F true true) - loglaw ν (F false true) - loglaw ν (F true false) + loglaw ν (F false false)) -
        (loglaw ν (middle (t+2) s c d true (middle (t+1) s c d true (F true true))) -
          loglaw ν (middle (t+2) s c d false (middle (t+1) s c d true (F true true))) -
          loglaw ν (middle (t+2) s c d true (middle (t+1) s c d false (F true true))) +
          loglaw ν (middle (t+2) s c d false (middle (t+1) s c d false (F true true))))) := by
  obtain ⟨C,hC,h⟩ := stretch_small hν hM
  refine ⟨C+C+(C+C),by positivity,?_⟩
  filter_upwards [h] with s hs F c d t h₁ h₂ hB hb hc
  have hn : t+1 ≠ t+2 := by fin_cases t <;> decide
  have a₁ := hs _ _ (t+1) c d t (.inl rfl) (h₁ true) (hB ..) (hB ..) (hb ..) (hb ..) hc
  have a₀ := hs _ _ (t+1) c d t (.inl rfl) (h₁ false) (hB ..) (hB ..) (hb ..) (hb ..) hc
  have b (u : Bool) := hs _ _ (t+2) c d t (.inr rfl) (((h₂ true).high hn (if u then c else c+s)).low hn (d+s))
    ((hB ..).middle (t+1) s c d u) ((hB ..).middle (t+1) s c d u) ((middle_subset ..).trans (hb ..))
    ((middle_subset ..).trans (hb ..)) hc
  refine Eq.mp (congrArg (Small ν t s _) ?_) ((a₁.sub a₀).add ((b true).sub (b false)))
  simp only [middle]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
