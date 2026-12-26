module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Charge

/-! The old column may be multiplied by any time and grade weights of modulus at most
one before the window estimates are applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ}
  {site : Fin K → V} {Λ : Scale V} {I : Option (Set V)} {τ : Record K → ℕ}

variable {ℓ : ℕ} {c e : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem bands_mono {Y : Type} [Fintype Y] {F G : Option (Set V) → Matrix Y Unit ℝ}
    (h : Lift.Bands Λ ℓ F c e)
    (hG : ∀ U, norm 4 (G U) ≤ norm 4 (F U)) :
    Lift.Bands Λ ℓ G c e :=
  ⟨(hG none).trans h.1,fun i hi t ht => (hG _).trans (h.2 i hi t ht)⟩

namespace Mask

variable (z : Mask K) {F : Stream K V}

omit [Fintype V] [DecidableEq V] in
theorem known_tree {T : Schatten.Tree (Record K)} {k : Fin K}
    (h : T.Known k.val fun ξ => F ξ k) :
    T.Known k.val fun ξ => z.act F ξ k := by
  intro ξ η he
  funext a c
  simp only [act,h ξ η he]

theorem cell_le (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (I : Option (Set V))
    (ξ : Record K) (k : Fin K) :
    norm 4 (Lift.cellRows site m J Λ I k (z.act F ξ k)) ≤
      norm 4 (Lift.cellRows site m J Λ I k (F ξ k)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _ _) ?_
  rw [unit_sq,unit_sq]
  refine sum_le_sum fun a _ => ?_
  change (if k.val < Report.final a then weight site m J Λ I a *
    (z.val k a.1.val * F ξ k (Report.table a) ()) else 0)^2 ≤
    (if k.val < Report.final a then weight site m J Λ I a * F ξ k (Report.table a) () else 0)^2
  split_ifs
  · rw [mul_left_comm,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (z.le _ _))
  · exact le_rfl

theorem cell_bands {ξ : Record K} {k : Fin K}
    (h : Lift.Bands Λ ℓ (fun U => Lift.cellRows site m J Λ U k (F ξ k)) c e) :
    Lift.Bands Λ ℓ (fun U => Lift.cellRows site m J Λ U k (z.act F ξ k)) c e :=
  bands_mono h fun U => z.cell_le site m J Λ U ξ k

theorem pulse_bands {ξ : Record K}
    (h : Lift.Bands Λ ℓ (fun U => Lift.pulse site m J Λ U (F ξ)) c e) :
    Lift.Bands Λ ℓ (fun U => Lift.pulse site m J Λ U (z.act F ξ)) c e :=
  bands_mono h fun U => z.pulse_le site m J Λ U ξ

end Mask

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
