module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Prepare both comparison windows on one lattice visit.
The floor is independent of the chosen center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Filter Real Reference.Compare Residue.Sheet
open Meet (PositiveScale window scale)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m : ℕ} {γ L : ℝ}
    {X : Type*} [NormedAddCommGroup X] {y : ℕ → ℤ → X}

/-- All translates of the distance vanish within a fixed multiple
of the time window, with the multiple specified before the visit. -/
def Small (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → ℤ → ℝ) : Prop :=
  ∀ C : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in l, ∀ j : ℤ,
    (j.natAbs:ℝ) ≤ C * window w n → d n j ≤ ε

theorem length_bound (hw : PositiveScale l w) (hm : 0 < m) (hL : 0 < L)
    (y : ℕ → ℤ → X) :
    ∀ᶠ n in l, length y w m L n ≤ L * m * window w n := by
  filter_upwards [hw.pos] with n hn
  rw [length,mul_assoc]
  have h := log_le_log (pow_pos hn m)
    (show w n ^ m ≤ scale (fun t => y t 0) w m n from le_add_of_nonneg_left (norm_nonneg _))
  rw [log_pow] at h
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  unfold window
  linarith only [h,(Nat.one_le_cast (α := ℝ)).mpr hm]

private theorem span_bound {b : ℝ} (hm : 0 < m) (hγ : 0 < γ)
    {j : ℤ} (hj : offset γ j ≤ span (b ^ (2*m))) :
    (j.natAbs:ℝ) ≤ (4*m/γ) * (1-log b) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
  rw [span,offset,log_pow,Nat.cast_mul,Nat.cast_ofNat] at hj
  linarith only [hj,(Nat.one_le_cast (α := ℝ)).mpr hm]

variable {d : ℕ → ℤ → ℝ}

/-- The floor is constant across the time window. -/
theorem cost (hw : PositiveScale l w) (r : ℕ → ℝ) :
    Cost l w r (fun s _ => w s) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hw.pos,hw.zero.eventually_le_const one_pos] with s hs hu j _
  rw [one_mul,sq]
  exact mul_le_of_le_one_left hs.le hu

theorem Small.prepare (h : Small l w d) (hw : PositiveScale l w)
    (hm : 0 < m) (hL : 0 < L) (hγ : 0 < γ)
    (hd : ∀ n j, 0 ≤ d n j) (hd' : ∀ n j, d n j ≤ 1) (y : ℕ → ℤ → X) :
    let r := length y w m L
    let f := comap (fun i : Point r => i.1) l
    let a := floorAt (r := r) (fun n _ => w n) m
    ∃ e : Point r → ℝ, Tendsto e f (𝓝 0) ∧
      ∀ᶠ i in f, Window (readAt d i) γ (a i) (e i) := by
  intro r f a
  have hp : Tendsto (fun i : Point r => i.1) f l := tendsto_comap
  have hm' : 0 < 2 * m := by positivity
  have ha : Tendsto a f (𝓝 0) := by
    have h' := (hw.zero.comp hp).pow (2*m)
    rw [zero_pow hm'.ne'] at h'
    exact h'
  let v (i : Point r) (k : ℤ) :=
    if offset γ k ≤ span (a i) then readAt d i k else 0
  let e (i : Point r) := max (a i) (⨆ k, v i k)
  have hpos : ∀ᶠ i in f, 0 < a i :=
    (hp.eventually hw.pos).mono fun _ hi => pow_pos hi _
  have he : Tendsto e f (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => hpos.mono fun _ hi =>
      (hb.trans hi).trans_le (le_max_left _ _),?_⟩
    intro ε hε
    filter_upwards [ha.eventually_lt_const hε,hp.eventually (length_bound hw hm hL y),
      hp.eventually (h (L*m+4*m/γ) (ε/2) (half_pos hε))] with i hi hr hh
    refine max_lt hi (lt_of_le_of_lt (ciSup_le ?_) (half_lt_self hε))
    intro k
    unfold v
    split
    · next hk =>
      have hs := span_bound (b := w i.1) hm hγ hk
      refine hh _ (le_trans (Nat.cast_le.mpr (Int.natAbs_add_le i.2.val k)) ?_)
      rw [Nat.cast_add,add_mul]
      exact add_le_add (i.2.property.trans hr) hs
    exact (half_pos hε).le
  refine ⟨e,he,?_⟩
  filter_upwards [hpos,he.eventually_le_const (exp_pos (-1))] with i hi hu
  refine ⟨hγ,hi,le_max_left _ _,hu,fun k hk => ⟨hd _ _,?_⟩⟩
  have hb : BddAbove (Set.range (v i)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    unfold v
    split
    · exact hd' _ _
    exact zero_le_one
  have hv := le_ciSup hb k
  rw [show v i k = readAt d i k from ite_eq_left hk] at hv
  exact hv.trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
