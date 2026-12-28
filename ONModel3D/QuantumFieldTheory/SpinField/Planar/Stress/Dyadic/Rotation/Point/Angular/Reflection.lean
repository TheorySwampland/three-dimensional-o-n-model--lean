module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition

/-!
# Logarithmic heights of the raw complex angular moments

A cost assertion is a simultaneous bound on all admissible tables of
one order. The two ways of reflecting a word control the same least
nonnegative cost, with no maximizing table required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

open QFTInfra.Foundation
open Real (exp)
open Grid (Law)
open Shear (Gap Good Regular gamma rotate slide)
open Harmonic (row seamCost period BoundedCharts Family coeff)

namespace Angular

variable {V : Signal} {L : ℕ → ℝ → ℝ} {ν : Law}
    {N C R b η H : ℝ} {d : ℕ} {t j : Fin 3}

open Real (log)

/-- Cost comparisons corresponding to full reflection and to removal
of the two middle spins. -/
structure Reflection (V : Signal) (N C : ℝ) : Prop where
  empty : ∀ b ∈ Icc (0 : ℝ) (N^16), Cost V N 0 b 0
  initial : ∀ d : ℕ, (d : ℝ) ≤ N → Cost V N d 0 (C*N^2)
  middle : ∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ N → ∀ b ∈ Icc (0 : ℝ) (N^16),
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → Cost V N (d-1) b A → Cost V N (d+1) b B →
      Cost V N d b ((A + B + C*N^2) / 2)
  step : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N → ∀ b ∈ Icc (0 : ℝ) (N^16),
    ∀ A : ℝ, 0 ≤ A → Cost V N (d-1) b A → Cost V N d b (A + 3*b + C*N^2)

/-- Include one to enforce the floor at zero after taking logarithms. -/
def measurements (V : Signal) (N : ℝ) (d : ℕ) (b : ℝ) : Set ℝ :=
  insert 1 {u | ∃ (t j : Fin 3) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)) (s η : ℝ),
    |s| = b ∧ Test N t j x η ∧ u = ‖weighted V d t j l x s η‖}

def heights (V : Signal) (N : ℝ) (d : ℕ) (b : ℝ) :=
  log (sSup (measurements V N d b))

theorem Cost.upper (hc : Cost V N d b H) (hh : 0 ≤ H) :
    ∀ x ∈ measurements V N d b, x ≤ exp H := by
  rintro x (rfl | ⟨t,j,l,x,s,η,hs,he,rfl⟩)
  · exact Real.one_le_exp_iff.mpr hh
  exact hc t j l x s η hs he

theorem Reflection.finite (hr : Reflection V N C) (hc : 0 ≤ C)
    (hd : (d : ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) :
    ∃ A, 0 ≤ A ∧ Cost V N d b A := by
  induction d with
  | zero => exact ⟨0, le_rfl, hr.empty b hb⟩
  | succ d ih =>
    obtain ⟨A, ha, he⟩ := ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hd)
    exact ⟨_, add_nonneg (add_nonneg ha (mul_nonneg (by norm_num) hb.1)) (by positivity),
      hr.step (d+1) (Nat.succ_pos _) hd b hb _ ha he⟩

theorem Reflection.upper (hr : Reflection V N C) (hc : 0 ≤ C)
    (hd : (d : ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) :
    BddAbove (measurements V N d b) := by
  obtain ⟨_, ha, he⟩ := hr.finite hc hd hb
  exact ⟨_, he.upper ha⟩

theorem Reflection.floor (hr : Reflection V N C) (hc : 0 ≤ C)
    (hd : (d : ℝ) ≤ N) (hb : b ∈ Icc 0 (N^16)) :
    1 ≤ sSup (measurements V N d b) :=
  le_csSup (hr.upper hc hd hb) (mem_insert _ _)

theorem Reflection.exact (hr : Reflection V N C) (hc : 0 ≤ C) :
    Exact V (heights V N) N := by
  constructor
  · intro d hd b hb t j l x s η he hx
    rw [heights, Real.exp_log (one_pos.trans_le (hr.floor hc hd hb))]
    exact le_csSup (hr.upper hc hd hb) (.inr ⟨t,j,l,x,s,η,he,hx,rfl⟩)
  intro d hd b hb H hh h
  rw [heights, Real.log_le_iff_le_exp (one_pos.trans_le (hr.floor hc hd hb))]
  exact csSup_le (show (measurements V N d b).Nonempty from ⟨1, mem_insert _ _⟩) (h.upper hh)

theorem Reflection.doubleConvex (hr : Reflection V N C) (hc : 0 ≤ C) (hn : 0 ≤ N) :
    DoubleConvex (heights V N) N C := by
  have h := hr.exact hc
  have hp (j : ℕ) (hj : (j : ℝ) ≤ N) (b : ℝ) (hb : b ∈ Icc 0 (N^16)) :
      0 ≤ heights V N j b := Real.log_nonneg (hr.floor hc hj hb)
  have hz : ((0 : ℕ) : ℝ) ≤ N := by simpa only [Nat.cast_zero] using hn
  refine ⟨fun b hb => le_antisymm (h.least 0 hz b hb _ le_rfl (hr.empty b hb))
      (hp 0 hz b hb), hp, ?_, ?_, ?_⟩
  · intro d hd
    exact h.least d hd 0 ⟨le_rfl, by positivity⟩ _ (by positivity) (hr.initial d hd)
  · intro d hd hd' b hb
    have hd₀ : (d : ℝ) ≤ N := by linarith only [hd']
    have hl := (Nat.cast_le.mpr (Nat.sub_le d 1)).trans hd₀
    have hu : ((d+1 : ℕ) : ℝ) ≤ N := by simpa using hd'
    have ha := hp _ hl b hb
    have hb' := hp _ hu b hb
    have he := hr.middle d hd hd' b hb _ _ ha hb'
      (h.upper _ hl b hb) (h.upper _ hu b hb)
    linarith only [h.least d hd₀ b hb _ (by positivity) he]
  intro d hd hd' b hb
  have hl := (Nat.cast_le.mpr (Nat.sub_le d 1)).trans hd'
  have ha := hp _ hl b hb
  have hb' := hb.1
  exact h.least d hd' b hb _ (by positivity)
    (hr.step d hd hd' b hb _ ha (h.upper _ hl b hb))

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
