module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Zero

/-! All possible choices in a row stay in the unobserved strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def sitesIn (r : ℕ) (p : ℤ) (g R : ℕ) : Finset (Fin r → Site) :=
  Fintype.piFinset fun _ => front₀ p g R R

theorem near (hx : x ∈ sitesIn r p g R) (i : Fin r) (c : Fin 3) :
    |(x i c:ℝ) - (![p,0,0] c:ℤ)| ≤ 32*R := by
  have h := mem_front₀.mp (Fintype.mem_piFinset.mp hx i)
  have h' : |x i c - ![p,0,0] c| ≤ (32*R:ℤ) := by
    simp only [abs_le] at h ⊢
    fin_cases c <;> simp <;> omega
  exact_mod_cast h'

theorem behind (hn : 15 ≤ n) (hg : 1 ≤ g) (hgr : (R:ℝ)/g ≤ n) :
    2*⌊(R:ℝ)/(n:ℝ)^20⌋₊ ≤ g := by
  have hn' : 15 ≤ (n:ℝ) := by exact_mod_cast hn
  have hg' : (0:ℝ) < g := by positivity
  have hm : 2*(n:ℝ) ≤ (n:ℝ)^20 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)) (by decide : 2 ≤ 20))
  have hl : 2*((R:ℝ)/(n:ℝ)^20) ≤ g := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_trans (by linarith [(div_le_iff₀ hg').mp hgr])
      (mul_le_mul_of_nonneg_left hm hg'.le)
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : (0:ℝ) ≤ R/(n:ℝ)^20))
    (by norm_num : (0:ℝ) ≤ 2)).trans hl

theorem zone (hn : 15 ≤ n) (hg : 1 ≤ g) (hl : g ≤ R) (hgr : (R:ℝ)/g ≤ n)
    (hd : ∀ i ∈ D, 8*d i ≤ g) (hx : x ∈ sitesIn r p g R)
    (hz : z ∈ choices d) (hu : U ⊆ D) : Zone ((n:ℝ)^20) R p (shifted x z U) := by
  intro i
  have h := mem_front₀.mp (Fintype.mem_piFinset.mp hx i)
  have ht := behind hn hg hgr
  have hh : ⌈2*(R:ℝ)⌉₊ = 2 * R := by exact_mod_cast Nat.ceil_natCast (2 * R)
  rw [hh,shifted]
  split
  · have := hd i (hu ‹_›)
    have := abs_le.mp (choices_step hz i 0).2
    simp only [Pi.add_apply]
    omega
  omega

theorem onChoices {B : ℝ} {F : (Fin r → Site) → ℝ}
    (hn : 15 ≤ n) (hg : 1 ≤ g) (hl : g ≤ R) (hgr : (R:ℝ)/g ≤ n)
    (hd : ∀ i ∈ D, 8*d i ≤ g) (hx : x ∈ sitesIn r p g R) (hz : z ∈ choices d)
    (hp : ∀ y v d T, (∀ U, Zone ((n:ℝ)^20) R p (shifted y v U)) →
      Retain (((n^5:ℕ):ℝ)^20) R y v d T →
        |mixed T F y v| ≤ B * rate T R d (1/4) * Count.fullPrice R y) :
    OnChoices (((n^5:ℕ):ℝ)^20) R B D d x z F := by
  intro T ht V hv ht'
  refine hp _ _ _ _ (fun U => ?_) ht'
  rw [shifted_move (Disjoint.mono_left hv sdiff_disjoint)]
  exact zone hn hg hl hgr hd hx hz (union_subset (hv.trans sdiff_subset) (inter_subset_left.trans ht))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
