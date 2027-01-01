module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Repeat

/-! Pass from finite measured arm sums to the actual update in the drift ideal. The ordinary and inserted readings are aligned at every cut before either series is summed. -/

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
    [CompleteSpace E] [CompleteSpace K] {c : ℝ}

def Measured (l : Filter ℕ) (w : ℕ → ℝ) (k : ℕ)
    (m : ℕ → E →L[ℝ] K →L[ℝ] K) (D : ℕ → Family ℕ X E)
    (U : ℕ → Family ℕ X (X →L[ℝ] K)) : Prop :=
  ∀ n N : ℕ, ∃ J : ℕ → ℕ, ((fun t => (1/2:ℝ)^J t) =O[l] fun t => w t ^ N) ∧
    (fun z : ℕ × X => U 0 z.1 n (fun _ => z.2) -
      partialRow k m D U (fun s => 2*J s) n z) =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n

variable (hm : ∀ j, ‖m j‖ ≤ (1/2:ℝ)^j*c)
    (hc : Summable (fun j : ℕ => (1/2:ℝ)^j*c))

omit [CompleteSpace E] in
theorem Measured.pair (h : Measured l w k m D U) (hk : k ≠ 0)
    (hp : Encodes (2*k) D P) (hs : Packed (2*k) U S)
    (hP : BoundedCoeff l P) (hS : BoundedCoeff l S) :
    Close l w (U 0) (pairSum hm hc k P S) := by
  intro n N
  obtain ⟨J,hJ,he⟩ := h n N
  exact (he.sub (tail_pair hm hc hk hp hs hP hS hJ n)).congr_left
    fun _ => sub_sub_sub_cancel_right _ _ _

theorem rejoined (hw : PositiveScale l w) (hk : k ≠ 0)
    (D₀ : Family ℕ X E) (hD₀ : BoundedCoeff l D₀)
    (hs : Packed (2*k) U S) (hS : BoundedCoeff l S)
    {V : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    (hv : Packed k U V) (hV : BoundedCoeff l V) :
    Close l w (pairSum hm hc k (Move.read (repeated (2*k)) D₀) S) (gather hm hc D₀ (track k V 0)) := by
  intro n N
  obtain ⟨b,hb⟩ := (geometric_depth hw N).exists
  have hh : (fun s => (1/2:ℝ)^(2 * depth w b s)) =O[l] fun s => w s ^ N := by
    refine (IsBigO.of_norm_le (g := fun s => (1/2:ℝ)^depth w b s) fun s => ?_).trans hb
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp := tail_pair hm hc hk (repeated_encoded _ D₀) hs (bounded_linear _ hD₀) hS hb n
  have hq := tail hm hc hD₀ (S := track k V 0) (bounded_linear _ hV)
    (J := fun s => 2*depth w b s) hh n
  refine (hp.sub hq).congr_left fun z => ?_
  rw [initial_arm hk hv,sub_sub_sub_cancel_right]

theorem Measured.modulo (h : Measured l w k m D U) (hw : PositiveScale l w) (hk : k ≠ 0)
    (hp : Encodes (2*k) D P) (hP : BoundedCoeff l P)
    (hstep : Modulo l w v P (Move.read (Fold.advance (2*k)) P))
    (hs : Packed (2*k) U S) (hS : BoundedCoeff l S)
    {V : Family ℕ X (Flow.Seq (X →L[ℝ] K))}
    (hv : Packed k U V) (hV : BoundedCoeff l V) :
    Modulo l w v (U 0) (gather hm hc (D 0) (track k V 0)) := by
  have hD : BoundedCoeff l (D 0) := by
    rw [← hp.initial]
    exact bounded_linear _ hP
  exact ((h.pair hm hc hk hp hs hP hS).modulo v).trans
    ((pair_modulo hm hc hp hk hw hstep hS).trans
      ((rejoined hm hc hw hk (D 0) hD hs hS hv hV).modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
