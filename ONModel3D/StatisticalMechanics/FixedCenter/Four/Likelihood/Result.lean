module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Slice

/-! The active-column comparisons used in the integration by parts.
Forward and reverse innovations satisfy the same estimate, for every
shift whose endpoints stay inside the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

open Filter
open scoped Topology

variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph N V E) (t : E → ℝ)
  (n : Flow (Side E)) (q : Base N V E) (W : Mesh.Sample m (Index E)) (i : Index E)

theorem compare (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1)
    (hsmall : b*C + 2*R ≤ 1/2) (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C)
    (hcount : (Arrow.total n i.1.1 : ℝ) ≤ K)
    (hrest : ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum W ((i.1.1,true),l) ≤ R)
    (hexp : Real.exp (L C K * (2*R)) ≤ 2) :
    ∀ w, Mesh.maximum w () < R → ∀ w', Mesh.maximum w' () < R →
      slice G t n q W i Δ w ≤ 2 * slice G t n q W i Δ w' := by
  intro w hw w' hw'
  have h₀ := Mesh.abs_X_le w () (Nat.zero_le m)
  have hr : 0 ≤ R := ((abs_nonneg _).trans h₀).trans hw.le
  have hn (j : Fin m) :
      |Mesh.X w (j.val+1) () - Mesh.X w' (j.val+1) ()| ≤ 2*R := by
    have hj := Nat.succ_le_of_lt j.isLt
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((Mesh.abs_X_le w () hj).trans hw.le)
      ((Mesh.abs_X_le w' () hj).trans hw'.le))
  exact (splice_bound G t n q W i hΔ hm hb hsmall hcentral hcount hrest
    w hw w' hw' (by positivity) hn).trans
      (mul_le_mul_of_nonneg_right hexp (slice_nonneg G t n q W i hΔ w'))

theorem shift_all (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1)
    (hsmall : b*C + 2*R ≤ 1/2) (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C)
    (hcount : (Arrow.total n i.1.1 : ℝ) ≤ K)
    (hrest : ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum W ((i.1.1,true),l) ≤ R)
    (rev : Bool) (j : Fin m) :
    ∀ r : ℝ, ∀ w, Mesh.maximum w () < R →
      Mesh.maximum (Innovation.shift rev j () r w) () < R →
      slice G t n q W i Δ (Innovation.shift rev j () r w) ≤
        Real.exp (L C K * |r|) * slice G t n q W i Δ w := by
  intro r w hw hs
  exact splice_bound G t n q W i hΔ hm hb hsmall hcentral hcount hrest
    _ hs w hw (abs_nonneg r) fun a => Innovation.abs_X_shift rev j () r w (a.val+1) ()

theorem shift (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1)
    (hsmall : b*C + 2*R ≤ 1/2) (hcentral : ‖q.2 (i.1.1.1,true)‖ ≤ C)
    (hcount : (Arrow.total n i.1.1 : ℝ) ≤ K)
    (hrest : ∀ l : Fin 2, ((i.1.1,true),l) ≠ i → Mesh.maximum W ((i.1.1,true),l) ≤ R)
    (rev : Bool) (j : Fin m) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ w, Mesh.maximum w () < R →
      Mesh.maximum (Innovation.shift rev j () r w) () < R →
      slice G t n q W i Δ (Innovation.shift rev j () r w) ≤
        Real.exp (L C K * |r|) * slice G t n q W i Δ w :=
  Eventually.of_forall (shift_all G t n q W i hΔ hm hb hsmall hcentral hcount hrest rev j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
