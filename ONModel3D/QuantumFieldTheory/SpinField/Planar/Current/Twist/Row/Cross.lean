module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Endpoint

/-! For a nearest-neighbor radius, every line ending beyond layer k
must have hit layer k. The factorial bound sends the time horizon to
infinity before any lattice limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge NonGaussian.Bridge.Sector

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def Neighbor (d : V → ℕ) : Prop :=
  ∀ x y, R.base.jump x y ≠ 0 → d y ≤ d x + 1

def layer (d : V → ℕ) (k : ℕ) : Finset V :=
  Finset.univ.filter fun y => d y = k

def beyond (d : V → ℕ) (k : ℕ) : Finset V :=
  Finset.univ.filter fun y => k < d y

variable {d : V → ℕ} {x : V} {k : ℕ} {C : ℝ} {q : V → ℝ}

private theorem cross_n (hd : Neighbor R d) (hC : 0 ≤ C)
    (hc : ∀ x q, 0 ≤ q → q ≤ 1 → R.M x q ≤ C)
    (n : ℕ) (hx : d x ≤ k) (hq : 0 ≤ q) (hu : q ≤ 1) :
    mass R (beyond d k) x q ≤ touch R (layer d k) n x q + tailBound R.base C n q := by
  induction n generalizing x q with
  | zero =>
    rw [tailBound_zero]
    exact (mass_le R _ hq x).trans ((hc x q hq hu).trans
      (le_add_of_nonneg_left (touch_nonneg R _ _ _ hq)))
  | succ n ih =>
    rcases hx.eq_or_lt with he | he
    · have hw : x ∈ layer d k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [touch_in R n hw]
      exact (mass_le R _ hq x).trans (le_add_of_nonneg_right (tailBound_nonneg _ hC _ hq))
    have hw : x ∉ layer d k := fun h => he.ne (Finset.mem_filter.mp h).2
    have hb : x ∉ beyond d k := fun h => he.not_gt (Finset.mem_filter.mp h).2
    let T : Reading V := ⟨_,continuous_tailBound R.base C n⟩
    have hs := step_local R x hq
      (F := mass R (beyond d k)) (G := touch R (layer d k) n + fun _ => T)
      (fun y hy _ hu' hu'' => ih ((hd x y hy).trans he)
        (update_nonneg hq x hu') ((update_le q x hu'').trans hu))
    rw [mass_step R _ hq, ite_eq_right hb, zero_add, touch_out R n hw]
    rw [map_add, Pi.add_apply, ContinuousMap.add_apply] at hs
    refine hs.trans (add_le_add le_rfl ?_)
    rw [step_eval]
    exact tailBound_step R.base hC n hq x

theorem cross (hd : Neighbor R d) (hx : d x ≤ k) :
    ∑ y ∈ beyond d k, endpoint R x y 1 ≤ hit R (layer d k) x := by
  have hc : Continuous fun q => ∑ y, R.M y q :=
    continuous_finsetSum _ fun y _ => R.continuous_M y
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := (1 : V → ℝ))).bddAbove_image hc.continuousOn
  have hu (y r) (hr : 0 ≤ r) (hr' : r ≤ 1) : R.M y r ≤ max C 0 :=
    (Finset.single_le_sum (f := fun z => R.M z r)
      (fun _ _ => R.M_nonneg _ _) (Finset.mem_univ _)).trans
      ((hC ⟨r,⟨hr,hr'⟩,rfl⟩).trans (le_max_left _ _))
  rw [← mass_eq, ← add_zero (hit R _ _)]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_tailBound R.base (max C 0) 1).const_add _)
  exact fun n => (cross_n R hd (le_max_right _ _) hu n hx zero_le_one le_rfl).trans
    (add_le_add (touch_le_hit R _ _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
