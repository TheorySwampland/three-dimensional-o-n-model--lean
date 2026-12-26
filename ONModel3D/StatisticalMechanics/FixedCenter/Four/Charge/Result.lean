module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.ChargeData.Result

/-! The variance cost with one independent sparse record. The weak axis is integrated through the full two-path matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Charge

open Moderate PhaseDiagram
open Moderate.Coupling (Distinct)

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {a b c d : Fin N}

theorem control (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 0 < t) (r : T → Bool) :
    Quote.Control hd.ab (pendantAction β p a b s h) c d h t (Diagonal.constant N) r
      (Form.q β p a b s h c (Chance.selected r) (Chance.source h t r)) where
  ha' := Diagonal.A_pos hβ p hd s hh ht r
  hq := Form.q_c2 hβ p a b s h c _ _
  hL ψ hψ _ := Form.hL hβ p hd.ab hd.bc hs h _ (fun i => by
    rw [Chance.source]
    exact add_nonneg hh (by split_ifs <;> first | exact ht.le | exact le_rfl)) ψ hψ
  diag i x := ⟨Diagonal.Hstar_nonneg hβ p hd hs hh ht r i i x,
    Diagonal.Hstar_le hβ p hd s hh ht r i i x,
    ChargeData.harmonic_le hβ p hd hs hh ht r i x,
    Diagonal.q_diagonal hβ p hd hs hs' hh hh' ht r i x⟩
  pair i j _ x := ⟨Diagonal.Hstar_nonneg hβ p hd hs hh ht r i j x,
    ChargeData.plane_le hβ p hd hs hh ht r i j x,
    Diagonal.t_Hstar_le hβ p hd hs hh ht r i j x⟩

theorem input (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ {a b c d : Fin N} (hab : a ≠ b),
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ {k : ℕ} {β s h t : ℝ},
    0 < β → 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → 0 < t →
      Cost.Input hab (dyadicAction β a b k s h) c d h t C := by
  have hκ := Diagonal.constant_pos N
  refine ⟨32 * (1+1/Diagonal.constant N),by positivity,?_⟩
  intro a b c d hab hac had hbc hbd hcd k β s h t hβ hs hs' hh hh' ht
  have hd : Distinct a b c d := ⟨hab,hcd,hac,had,hbc,hbd⟩
  let p := dyadicProjection k
  exact Quote.input hab hac had hbc hbd hcd β p s h ht hκ
    (ChargeData.diag hβ.le p hd hs hh.le) (ChargeData.pair hβ.le p hd hs hh.le)
    fun r => ⟨_,control hβ.le p hd hs hs' hh.le hh' ht r⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Charge
end
