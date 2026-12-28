module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Tail

/-! Derive actual-depth agreement without any growth assumption
on the operator norms of the common-depth coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Asymptotics

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {a w : ι → ℝ} {Z : ι → T}
    {raw : ι → FormalMultilinearSeries ℝ E T}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}
    {N M : ℕ}

/-- The fixed degrees at actual depth have a reserve in the weight.
Only adjacent refinements *in the direction of the visit* are needed. -/
structure Directional (l : Filter ι) (y : ι → E) (a : ι → ℝ)
    (raw : ι → FormalMultilinearSeries ℝ E T) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop where
  bounded : BoundedCoeff l raw
  continuous : ∀ B, cut B =O[l] fun _ => (1:ℝ)
  stationary : Reserve l a (fun B s => cut B s (Z s) - Z s)
  exterior : ∀ i, Reserve l a (fun B s => cut B s (term raw i y s) - term raw i y s)
  adjacent : ∀ B i, Adjacent l a (fun D => term (layer B D) i y)
    (fun s => cut B s (term raw i y s))
  opened : ∀ B, ∃ L H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ S,
    Opened l y a Z (cut B) (layer B D) S L H c D

/-- Choose the intermediate degree before the depth and the degree of
the actual substitution, even when the only growth estimates come from
the individual ordinary words and templates. -/
theorem Directional.interior (h : Directional l y a raw Z cut layer)
    (ha : PositiveScale l a) (B R k : ℕ) :
    ∃ j ≥ k, (fun s => cut B s (jet raw j y s) - cut B s (Z s)) =O[l]
      fun s => a s ^ R := by
  obtain ⟨L, H, c, _, _, hd⟩ := h.opened B
  obtain ⟨b, hb⟩ := exists_nat_gt (2*L)
  let j := k + 2*(b+R)
  have href : ∀ᶠ D in atTop, ∀ i ∈ range (j+1),
      (fun s => term (layer B D) i y s - cut B s (term raw i y s)) =O[l]
        fun s => a s ^ R := (eventually_all_finset _).mpr
          fun i _ => (h.adjacent B i).accurate ha R
  have hp := (of_slots ha h.opened).substitution ha B R
  obtain ⟨D, ⟨S, hs⟩, hr, hm⟩ := (hd.and (href.and hp)).exists
  obtain ⟨m, hjm, hu⟩ := ((eventually_ge_atTop j).and hm).exists
  have ht := hs.tail ha (R := R) hb.le (by unfold j; omega) hjm
  have he := IsBigO.fun_sum (A := fun i s =>
    term (layer B D) i y s - cut B s (term raw i y s)) hr
  refine ⟨j, Nat.le_add_right _ _, ((hu.sub ht).sub he).congr_left fun s => ?_⟩
  rw [sub_sub_sub_cancel_left, sum_sub_distrib, ← map_sum]
  exact sub_sub_sub_cancel_left _ _ _

/-- Recover the fixed actual polynomial by paying the graph cutoff on
the first k degrees only. -/
theorem Directional.raw_bound (h : Directional l y (scale y w M) raw Z cut layer)
    (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : N ≤ M) (hN : 0 < N) (k : ℕ) :
    (fun s => jet raw k y s - Z s) =O[l] error y w k N := by
  let R := k + N + 3
  have hR := hs.scale_power hM (show k < R by unfold R; omega)
  have ha := hs.positive hw (hN.trans_le hM)
  have hext : ∀ᶠ B in atTop, ∀ i ∈ range (k+1),
      (fun s => cut B s (term raw i y s) - term raw i y s) =O[l]
        fun s => scale y w M s ^ R := (eventually_all_finset _).mpr
          fun i _ => (h.exterior i).accurate ha R
  obtain ⟨B, hZ, he⟩ := ((h.stationary.accurate ha R).and hext).exists
  obtain ⟨j, hj, hi⟩ := h.interior ha B R k
  have ht := (h.bounded.tail hs.displacement hj).trans (hs.power k N)
  have hm := apply_bound (h.continuous B) ht
  simp only [one_mul, map_sub] at hm
  have he' := (IsBigO.fun_sum (A := fun i s =>
    cut B s (term raw i y s) - term raw i y s) he).trans hR
  refine ((((hi.trans hR).sub hm).add (hZ.trans hR)).sub he').congr_left fun s => ?_
  rw [sub_sub_sub_cancel_left, sub_add_sub_cancel, sum_sub_distrib, ← map_sum]
  exact sub_sub_sub_cancel_left _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
