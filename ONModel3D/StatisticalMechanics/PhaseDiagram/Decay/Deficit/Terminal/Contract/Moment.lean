module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Estimate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Dense

/-! Moments of one directional test on all ordinary sites. Bringing the sum of
products through the screened functional gives the many-column expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset MeasureTheory Report Deficit.Subspace Table.Partition

variable {m r b : ℕ} {V W Ω : Type} [Fintype V] [DecidableEq V]
    {L : (Fin b → V) → ℝ} {E F : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {u : V → ℝ}

def directional (L : (Fin b → V) → ℝ) (Z : (Fin b → V) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ x, L x * Z x ω

omit [DecidableEq V] in
theorem directional_pow (L : (Fin b → V) → ℝ) (Z : (Fin b → V) → Ω → ℝ) (m : ℕ) :
    (fun ω => directional L Z ω ^ m) = fun ω =>
      ∑ x : Slot m b → V, Table.Symmetric.power L x * ∏ i, Z (fun a => x (i,a)) ω := by
  funext ω
  have h := Screen.inner_pow (J := Fin m) L (fun x => Z x ω)
  rw [Fintype.card_fin] at h
  exact h.trans (Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ (fun _ => rfl))

/-- The screened mean table on any subset of the columns. -/
def vector (E F : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ) : Family (Slot m b) V :=
  fun _ x => F (shifted E Q u x)

omit [Fintype V] [DecidableEq V] in
theorem vector_sym (A : Finset (Slot m b)) :
    Table.Symmetric.IsSymmetric (vector E F Q u A) :=
  fun π x => congrArg F (shifted_equiv E Q u π x)

variable [MeasurableSpace Ω] {K l : ℕ} {P : Protocol W K} {q : W → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K} {G : Record K → Ω → ℝ}

omit [DecidableEq V] in
theorem tame_directional {Z : (Fin b → V) → Ω → ℝ} (hZ : ∀ x, Tame (Z x)) :
    Tame (directional L Z) :=
  Screen.tame_sum univ fun x _ => (Screen.tame_const _).mul (hZ x)

omit [DecidableEq V] in
theorem many (hq : Regular q μ) (hG : Weight G) {Z : (Fin b → V) → Ω → ℝ}
    (hZ : ∀ x, Tame (Z x)) (m : ℕ) :
    passing P q μ l ξ G (fun ω => directional L Z ω ^ m) =
      ∑ x : Slot m b → V, Table.Symmetric.power L x *
        passing P q μ l ξ G (fun ω => ∏ i, Z (fun a => x (i,a)) ω) := by
  rw [directional_pow,passing_sum hq hG univ (fun x => (Screen.tame_const _).mul
    (Screen.tame_prod univ fun _ _ => hZ _))]
  exact sum_congr rfl fun _ _ => passing_smul _ _

theorem passing_moment (hq : Regular q μ) (hG : Weight G)
    (hF : LinearOn (passing P q μ l ξ G) Q)
    (hZ : ∀ x : Fin b → V, Tame (shifted E Q u x))
    (hr : 1 ≤ r) (hm : r ≤ 4*m) (hm' : m*b ≤ r) (hL : Direction r L)
    (hK : Mixed (m := m) (b := b) (blocks E Q) ((r:ℝ)^(-100:ℝ)))
    (hz : ∀ A : Finset (Slot m b), size (vector E (passing P q μ l ξ G) Q u A) ≤
      (r:ℝ)^((0.30:ℝ)*#A+0.002*r)) :
    |passing P q μ l ξ G (fun ω => directional L (shifted E Q u) ω ^ m)| ≤
      384^m * (r:ℝ)^(slope b*m+0.002*r) := by
  rw [many hq hG hZ]
  simp_rw [expansion hF E u]
  have h := sum_bound hr hm hm' hL hK (vector E (passing P q μ l ξ G) Q u) vector_sym hz
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
