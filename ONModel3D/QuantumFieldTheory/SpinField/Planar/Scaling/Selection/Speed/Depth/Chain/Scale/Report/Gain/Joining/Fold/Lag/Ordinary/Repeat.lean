module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Series

/-! Repeat a single unshifted chart at every lag with the identical discount. Each parity class is now a bounded linear image of the same chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open scoped Topology Ring

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {k : ℕ} {v : Family ℕ X X} {P : Family ℕ X (Flow.Seq E)}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {D : ℕ → Family ℕ X E} {U : ℕ → Family ℕ X (X →L[ℝ] K)}
    {S : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    {m : ℕ → E →L[ℝ] K →L[ℝ] K} {J : ℕ → ℕ} {r : ℕ}
    [CompleteSpace E]

def repeated (k : ℕ) : E →L[ℝ] Flow.Seq E :=
  (select (fun i => i/k) (fun _ => 0) 1).comp copies

theorem repeated_apply (k : ℕ) (u : E) (i : ℕ) :
    repeated k u i = discount k i • u := by
  change gain 0 1 • copies u (i/k) = _
  rw [copies_apply,gain,ite_eq_right (by decide : (0:ℕ) ≠ 1),one_smul]
  rfl

theorem repeated_encoded (k : ℕ) (D₀ : Family ℕ X E) :
    Encodes k (fun _ => D₀) (Move.read (repeated k) D₀) :=
  fun _ _ _ _ => repeated_apply _ _ _

theorem repeated_side (hk : k ≠ 0) (hr : r ≤ 1) (D₀ : Family ℕ X E) :
    Move.read (Ordinary.side k r) (Move.read (repeated (2*k)) D₀) = Move.read copies D₀ := by
  funext s n
  ext1 x
  refine Flow.Seq.ext fun j => ?_
  rw [(repeated_encoded _ D₀).side hk hr]
  exact (copies_apply (D₀ s n x) j).symm

theorem Encodes.fixed (hp : Encodes (2*k) D P) (hk : k ≠ 0) (hr : r ≤ 1)
    (hw : PositiveScale l w) (hv : Modulo l w v P (Move.read (Fold.advance (2*k)) P)) :
    Modulo l w v (Move.read (Ordinary.side k r) P)
      (Move.read (Ordinary.side k r) (Move.read (repeated (2*k)) (D 0))) := by
  rw [repeated_side hk hr,← hp.initial]
  exact side_modulo hw hk hv hr

variable [CompleteSpace K] {c : ℝ}
    (hm : ∀ j, ‖m j‖ ≤ (1/2:ℝ)^j*c)
    (hc : Summable (fun j : ℕ => (1/2:ℝ)^j*c))

theorem pair_modulo (hp : Encodes (2*k) D P) (hk : k ≠ 0)
    (hw : PositiveScale l w) (hv : Modulo l w v P (Move.read (Fold.advance (2*k)) P))
    (hs : BoundedCoeff l S) :
    Modulo l w v (pairSum hm hc k P S)
      (pairSum hm hc k (Move.read (repeated (2*k)) (D 0)) S) := by
  have he (r : ℕ) (hr : r ≤ 1) :=
    read_modulo (E := Flow.Seq E) (G := Flow.Update X K) (Flow.gather («W» := X) (paired_bound hm r) hc) hw (hp.fixed hk hr hw hv)
  have h (r : ℕ) (hr : r ≤ 1) := (he r hr).left
    (ContinuousLinearMap.id ℝ (Flow.Seq (X →L[ℝ] K) →L[ℝ] X →L[ℝ] K))
    (u := Move.read (Ordinary.side k r) S) (bounded_linear _ hs)
  exact (h 0 (by decide)).add (h 1 le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
