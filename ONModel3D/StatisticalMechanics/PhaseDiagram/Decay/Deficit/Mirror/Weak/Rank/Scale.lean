module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Family

/-! Combine the rank price with one gain per separated cluster. Both exponents are fixed before taking the large depth ratio limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

def baseExponent : ℝ := 1 / 10^9

def close (X : ℝ) := X ^ baseExponent

def far (X : ℝ) := X ^ (1/100:ℝ)

def bonus (X : ℝ) := X ^ (1/10000:ℝ)

def chargePower (X : ℝ) := X ^ (2.000002:ℝ)

def Few (h m : ℕ) := 10^9 * h < m

theorem Few.cast {h m : ℕ} (hh : Few h m) : 10^9 * (h:ℝ) < m := by
  unfold Few at hh
  exact_mod_cast hh

theorem close_one (hx : 1 ≤ X) : 1 ≤ close X :=
  Real.one_le_rpow hx (by norm_num [baseExponent])

theorem bonus_one (hx : 1 ≤ X) : 1 ≤ bonus X :=
  Real.one_le_rpow hx (by norm_num)

variable [Fintype ι] {H : Finset ι}

def selected (x : ι → Site) (X : ℝ) (E : Finset ι) := kept x (close X) (far X) E

theorem paid (hx : 1 ≤ X) (hy : 4*close X < far X)
    (hn : ∀ i ∉ E, |(x i 0:ℝ)| ≤ close X) (hp : ∀ i ∉ H, Paired x (close X) i)
    (he : Few #E (Fintype.card ι)) (hh : Few #H (Fintype.card ι)) :
    chargePower X ^ Fintype.card ι ≤ price X x * bonus X ^ #(selected x X E) := by
  have h₀ := (zero_le_one.trans (close_one hx))
  have he' := he.cast
  have hh' := hh.cast
  let U := exposed x (close X) (far X)
  unfold chargePower bonus
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx),← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  rcases le_total (Fintype.card ι:ℝ) (16*#U) with h|h
  · refine price_lower hx (by norm_num [baseExponent]) (by norm_num [baseExponent])
      (small_rank hn hp) ?_
    have h₁ : (#U:ℝ) ≤ 2 * #(groups x (close X) (far X)) := by
      exact_mod_cast groups_card h₀ x (far X)
    have h₂ : (#(groups x (close X) (far X)):ℝ) ≤ #(selected x X E) + (#E:ℝ) := by
      exact_mod_cast kept_card hy x E
    norm_num [alpha,baseExponent]
    linarith
  have h₃ : close X ≤ far X := by linarith
  refine price_lower (u := 1/100) hx (by norm_num) (by norm_num)
    (large_rank h₃ hn hp) ?_
  have h₄ : 0 ≤ (#(selected x X E):ℝ) := Nat.cast_nonneg _
  unfold U far at h
  norm_num [alpha]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
