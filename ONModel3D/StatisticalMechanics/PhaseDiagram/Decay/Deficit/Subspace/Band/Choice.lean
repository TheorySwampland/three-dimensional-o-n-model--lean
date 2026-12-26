module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Count

/-! Finite products of dyadic differences of consecutive projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}

namespace Mesh

variable (M : Mesh A R r p ε) (T : Finset (Fin f)) (l : Fin f → Fin M.B)

def depth (e : Fin f) : ℕ := Nat.log 2 (M.initial T l e)

theorem depth_eq (e) : 2^M.depth T l e = M.initial T l e := by
  obtain ⟨m, hm⟩ := M.initial_pow T l e
  rw [depth, hm, Nat.log_pow (by decide : 1 < 2)]

/-- Positive indices denote differences of consecutive projections. The
zero index retains the projection at the initial side. -/
def choices (e : Fin f) : Finset ℕ :=
  let X := (Finset.range (M.depth T l e)).image Nat.succ
  if e ∈ T then insert 0 X else X

abbrev Choice := ↥(Fintype.piFinset (M.choices T l))

def scale (e : Fin f) : ℕ → ℕ
  | 0 => M.initial T l e
  | n+1 => 2^n * 2

theorem divides (z : M.Choice T l) (e) :
    M.scale T l e (z.val e) ∣ M.initial T l e := by
  have he := Fintype.mem_piFinset.mp z.property e
  cases hz : z.val e with
  | zero => exact dvd_refl _
  | succ n =>
    have hn : n < M.depth T l e := by
      by_cases h : e ∈ T <;> simpa [choices, hz, h] using he
    rw [scale, ← pow_succ, ← M.depth_eq T l e]
    exact pow_dvd_pow 2 hn

theorem zero_exception (z : M.Choice T l) (e) (hz : z.val e = 0) : e ∈ T := by
  by_contra h
  have he := Fintype.mem_piFinset.mp z.property e
  simp [choices, hz, h] at he

end Mesh

namespace Basis

variable (P : Basis M k b) (T : Finset (Fin f)) (l : Fin f → Fin M.B)

def step (e : Fin f) : ℕ → Site → Site → ℝ
  | 0 => P.E (M.initial T l e)
  | n+1 => fun x y => P.E (2^n) x y - P.E (2^n*2) x y

theorem step_estimate (e) (n : ℕ) (x y : Site) :
    |P.step T l e n x y| ≤ 9*b / (M.scale T l e n:ℝ)^3 := by
  cases n with
  | zero => exact (enlarge_low (P.low _ (M.initial_pos T l e)) P.nine).bound x y
  | succ n =>
    have hd : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
    rw [step, Mesh.scale]
    refine (abs_sub _ _).trans ((add_le_add ((P.low _ hd).bound x y)
      ((P.low (2^n*2) (by omega)).bound x y)).trans_eq ?_)
    push_cast
    field_simp
    ring

def band (z : M.Choice T l) : Band M k b T l where
  d e := M.scale T l e (z.val e)
  H e := P.step T l e (z.val e)
  divides := M.divides T l z
  estimate e := P.step_estimate T l e _
  kind e := by
    cases hz : z.val e with
    | zero =>
      have he := M.zero_exception T l z e hz
      exact Or.inr ⟨he, by simp [Mesh.scale, Mesh.initial, he],
        enlarge_low (P.low _ (M.initial_pos T l e)) P.nine⟩
    | succ n => exact Or.inl ((P.low _ (Nat.one_le_pow n 2 (by decide))).band
        (P.low _ (Nat.one_le_iff_ne_zero.mpr (by positivity))))

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
