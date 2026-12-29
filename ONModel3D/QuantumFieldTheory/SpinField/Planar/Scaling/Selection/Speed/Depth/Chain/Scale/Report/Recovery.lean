module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove the discounted maxima from the strong comparison.
An estimate on one local square-root window at a time suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Filter Real Reference Reference.Compare Residue.Sheet
open Meet (PositiveScale window scale)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {m k a : ℕ} {γ L κ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}

def gap (D : Detector A X) (p q : ℕ → ℤ → Letters A) (n : ℕ) (j : ℤ) :=
  D.read (p n j) - D.read (q n j)

def strong (k a : ℕ) (p q : ℕ → ℤ → Letters A) (n : ℕ) (j : ℤ) :=
  distance k a (p n j) (q n j)

/-- Local conclusion at an undiscounted center with the
square-root input there. The same second moment is used at
all translates of the tested window. -/
def Estimate (l : Filter ℕ) (w : ℕ → ℝ) (D : Detector A X)
    (p q : ℕ → ℤ → Letters A) (m k a : ℕ) (γ : ℝ) : Prop :=
  ∀ L : ℝ, ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ B > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ᶠ n in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L * window w n →
      ∀ H, w n ^ (2*m) ≤ H → H ≤ δ →
      (∀ j : ℤ, 4 * offset γ j ≤ 1 - log H → strong 2 a p q n (i+j) ≤ √H) →
      max (strong 2 a p q n i) (strong k a p q n i) ≤ B * (‖gap D p q n i‖ + H ^ 2) ∧
      ∀ t : ℤ, t.natAbs ≤ N → ‖gap D p q n (i+t) - gap D p q n i‖ ≤
        ε * ‖gap D p q n i‖ + B * H ^ 2

omit [NormedSpace ℝ X] in
private theorem center_bound {y : ℕ → ℤ → X} {d : ℕ → ℤ → ℝ}
    {e : Point (length y w m L) → ℝ} {i : Point (length y w m L)}
    (hγ : 0 < γ) (hl : length y w m L i.1 ≤ L * m * window w i.1)
    {j : ℤ} {H : ℝ}
    (hj : Admissible (readAt d i) γ (floorAt (fun n _ => w n) m i) (e i) j H) :
    ((i.2.val+j).natAbs:ℝ) ≤ (L*m + 2*m/γ) * window w i.1 := by
  have hs := hj.inner
  rw [offset,floorAt,log_pow,Nat.cast_mul,Nat.cast_ofNat] at hs
  refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
  rw [Nat.cast_add,add_mul]
  refine add_le_add (i.2.property.trans hl) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
  unfold window
  linarith only [hs,Nat.cast_nonneg (α := ℝ) m]

theorem Estimate.recovers (h : Estimate l w D p q m k a γ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hu : ∀ B x, 0 < entries u B x)
    (hw : PositiveScale l w) (hm : 0 < m) (ha : 0 < a) (hL : 0 < L) (hγ : 0 < γ) :
    let y := gap D p q
    Recovers l (length y w m L) y (fun s _ => w s) (strong k a p q) m := by
  intro y
  let r := length y w m L
  let f := comap (fun i : Point r => i.1) l
  let a₀ := floorAt (r := r) (fun n _ => w n) m
  let d := strong 2 a p q
  let v := strong k a p q
  have hf : Tendsto (fun i : Point r => i.1) f l := tendsto_comap
  obtain ⟨e,he,hwindow⟩ := (hp.small hq hu (k := 2) two_pos ha).prepare hw hm hL hγ
    (fun _ _ => distance_nonneg _ _ _ _) (fun _ _ => distance_le_one _ _ _ _) y
  obtain ⟨B,hB,hdet⟩ := detector D a
  have aux (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ᶠ i in f, ∀ j H,
      Admissible (readAt d i) γ (a₀ i) (e i) j H →
      max (readAt d i j) (readAt v i j) ≤ C * (‖readAt y i j‖ + H ^ 2) ∧
      ∀ t : ℤ, t.natAbs ≤ N → ‖readAt y i (j+t) - readAt y i j‖ ≤
        ε * ‖readAt y i j‖ + C * H ^ 2 := by
    obtain ⟨C,hC,δ,hδ,hh⟩ := h (L*m + 2*m/γ) N ε hε
    refine ⟨C,hC,?_⟩
    filter_upwards [hf.eventually hh,he.eventually_le_const hδ,
      hf.eventually (length_bound hw hm hL y)] with i hi hu' hl j H hj
    have hnear (t : ℤ) (ht : 4 * offset γ t ≤ 1 - log H) :
        strong 2 a p q i.1 (i.2.val + j + t) ≤ √H := by
      rw [add_assoc]
      exact hj.near t ht
    have hh' := hi _ (center_bound hγ hl hj) H hj.floor (hj.upper.trans hu') hnear
    refine ⟨hh'.1,fun t ht => ?_⟩
    simp only [readAt,← add_assoc]
    exact hh'.2 t ht
  refine ⟨γ,e,d,hγ,he,hwindow,⟨B,hB.le,.of_forall fun _ _ _ => hdet _ _⟩,?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := aux 0 1 one_pos
    exact ⟨C,hC,hc.mono fun _ hi j H hj => (hi j H hj).1⟩
  intro N ε hε
  obtain ⟨C,hC,hc⟩ := aux N ε hε
  exact ⟨C,hC,hc.mono fun _ hi j H hj => (hi j H hj).2⟩

theorem Estimate.envelope (h : Estimate l w D p q m k a γ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ) (hu : ∀ B x, 0 < entries u B x)
    (hw : PositiveScale l w) (hm : 0 < m) (ha : 0 < a) (hγ : 0 < γ) (L : ℝ) (hL : 0 < L) :
    let r := scale (fun n => gap D p q n 0) w m
    Meet.Envelope l (fun n => L * window r n) r (strong k a p q) :=
  (h.recovers hp hq hu hw hm ha hL hγ).envelope (cost hw _) (hw.pos.mono fun _ hn => hn.le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Meet.Reading.Tests A E}

theorem clipped (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (hu : ∀ B x, 0 < entries u B x) (hw : PositiveScale l w) (hm : 0 < m)
    (Q : ∀ n j, Meet.Reading.Sample B (q n j)) (a : ℕ → ℕ)
    (he : ∀ k : ℕ, 2 ≤ k → 0 < a k ∧ ∃ γ > (0:ℝ), Estimate l w D p q m k (a k) γ) :
    Meet.Clipping.Reports l (scale (fun n => gap D p q n 0) w m)
      (Meet.Reading.reports Meet.Reading.cubes Q p) (weight a) := by
  apply reports a Q
  intro k hk
  obtain ⟨ha,γ,hγ,h⟩ := he k hk
  exact h.envelope hp hq hu hw hm ha hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
