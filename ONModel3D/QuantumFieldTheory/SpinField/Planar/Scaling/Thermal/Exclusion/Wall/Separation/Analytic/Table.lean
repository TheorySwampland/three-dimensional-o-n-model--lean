module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Travel

/-! A single bound covers all entries of a finite family of tables.
The signed angular test remains the same at every center and on every
path between the centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι κ G : Type*} {l : Filter ι} {N : ι → ℕ} {r : ℝ} {m n : ℕ}
    {W : ι → Stress.Fixed.Observable} {x : ι → Fin m → Site}
    {f : Filter κ} {a : κ → ℝ} {X : ι → Fin m → Stress.Fixed.Observable}

theorem family [Finite G] (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hu : r ≤ 1)
    (T : G → ι → Fin m → Stress.Fixed.Observable)
    (h : ∀ g k, Priced l N (fun i => T g i k)) :
    ∃ B > (0:ℝ), ∀ᶠ i in l, ∀ (g : G) x z, Clear (N i) r (W i) x →
      (∀ k, dist (z k) (x k) ≤ r*N i) → |value (W i) z (T g i)| ≤ B := by
  choose B _ hb using fun g => uniform ht hn hw (h g) hr hu
  obtain ⟨D,hD⟩ := (Set.finite_range B).bddAbove
  refine ⟨max D 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi g x z hx hz
  exact (hi g x z hx hz).trans ((hD (Set.mem_range_self g)).trans (le_max_left ..))

def trajectory (N : ι → ℕ) (x : ι → Fin m → Site) (W : ι → Stress.Fixed.Observable)
    (X : ι → Fin m → Stress.Fixed.Observable) (a : κ → ℝ) (e : Fin n ≃ Fin m × Fin 3)
    (z : κ × ι) := lattice e ⌊a z.1*N z.2⌋₊ (x z.2) (W z.2) (X z.2)

theorem first (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hu : r ≤ 1)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hx : ∀ᶠ i in l, Clear (N i) r (W i) (x i))
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (e : Fin n ≃ Fin m × Fin 3) (v : Fin n → ℝ) (t : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ i in f.curry l, ∀ j,
      |step (a i.1)⁻¹ (trajectory N x W X a e i) j (ticks ι a v t t i)| ≤ B := by
  have hN : Tendsto (fun i : κ × ι => N i.2) (f.curry l) atTop :=
    hn.comp (tendsto_snd.mono_left curry_le_prod)
  obtain ⟨B,hB,hb⟩ := family ht hN (fun i => hw i.2) hr hu
    (fun j i => letters e ⌊a i.1*N i.2⌋₊ (a i.1)⁻¹ (X i.2) j)
    (first_price ht hn hs ha hX e)
  obtain ⟨_,_,hf⟩ := costs hX hr hu
  have ho : Tendsto Prod.snd (f.curry l) l := tendsto_snd.mono_left curry_le_prod
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,ho.eventually hx,ho.eventually hf] with i hi hx' hf' j
  have hW : IsBoundedObservable (W i.2) := ⟨(hw _).1,1,(hw _).2⟩
  rw [trajectory,increment hW (fun k => (hf' k).1)]
  refine hi j (x i.2) _ hx' ?_
  intro k
  have he : move e ⌊a i.1*N i.2⌋₊ (x i.2) (ticks ι a v t t i) k = x i.2 k := by
    funext j
    simp [move,ticks]
  rw [he,dist_self]
  positivity

theorem mixed (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hu : r ≤ 1)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hx : ∀ᶠ i in l, Clear (N i) r (W i) (x i))
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (e : Fin n ≃ Fin m × Fin 3) (v : Fin n → ℝ) (t : ℝ) :
    ∃ B > (0:ℝ), Second (f.curry l) (fun i => (a i.1)⁻¹) (trajectory N x W X a e)
      (ticks ι a v t) t B := by
  have ho : Tendsto Prod.snd (f.curry l) l := tendsto_snd.mono_left curry_le_prod
  have hN : Tendsto (fun i : κ × ι => N i.2) (f.curry l) atTop := hn.comp ho
  obtain ⟨B,hB,hb⟩ := family ht hN (fun i => hw i.2) hr hu
    (fun (b : Fin n × Fin n) i => letters e ⌊a i.1*N i.2⌋₊ (a i.1)⁻¹
      (letters e ⌊a i.1*N i.2⌋₊ (a i.1)⁻¹ (X i.2) b.1) b.2)
    (fun b => second_price ht hn hs ha hX e b.1 b.2)
  obtain ⟨_,_,hf⟩ := costs hX hr hu
  refine ⟨B,hB,?_⟩
  filter_upwards [short_paths (l := l) e N x hr hs ha v t] with u hu'
  filter_upwards [hb,ho.eventually hx,ho.eventually hf,hu'] with i hi hx' hf' hm z hz j k
  have hW : IsBoundedObservable (W i.2) := ⟨(hw _).1,1,(hw _).2⟩
  have hb' := fun b => (hf' b).1
  rw [trajectory,increment hW hb',increment hW (letter_bounded hb' _ _ _)]
  exact hi (j,k) (x i.2) _ hx' (hm z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
