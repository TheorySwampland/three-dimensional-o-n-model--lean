module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! The stationary specialization uses only the actual moving density
and the stationary mass. The raw-mark records, reference pairs and
terminal record are all observations of one sparse history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Filter Finset PowerSeries Real
open Meet.Sparse

namespace Reading

/-- A physical reading and the evaluation of its moving counterpart
are obtained using the same unconditioned observation kernel. -/
def Observed (v : Reading) (P : Meet.Pair) (Z : P.Ω → ℝ) (m : ℕ) : Prop :=
  ∃ K : P.Ω → v.Ω → ℝ,
    (∀ x ∈ P.atoms, ∀ y ∈ v.atoms, 0 ≤ K x y) ∧
    (∀ x ∈ P.atoms, ∑ y ∈ v.atoms, K x y ≤ 1) ∧
    ∀ y ∈ v.atoms,
      v.p y = ∑ x ∈ P.atoms, P.p x * K x y ∧
      read m (v.q y) = ∑ x ∈ P.atoms, P.q x * Z x * K x y

theorem Observed.bound {v : Reading} {P : Meet.Pair} {Z : P.Ω → ℝ} {m : ℕ}
    (h : v.Observed P Z m) :
    v.variation m ≤ Meet.Sparse.variation P.atoms P.p (fun x => P.q x * Z x) := by
  obtain ⟨K, hK, hm, he⟩ := h
  refine le_trans (le_of_eq ?_) (Meet.Sparse.postprocess _ _ K _ _ hK hm)
  unfold Reading.variation Meet.Sparse.variation
  exact sum_congr rfl fun y hy => by rw [(he y hy).1, (he y hy).2]

end Reading

/-- Include the ring label along with the raw mark. No variation is
summed separately at a fixed tolerance over the possible labels. -/
def Sensor.joint {t : Table} {i : t.I} (v : Sensor t i) : Reading where
  Ω := Σ y, (v.single y).Ω
  atoms := v.keys.sigma fun y => (v.single y).atoms
  p x := (v.single x.1).p x.2
  q x := (v.single x.1).q x.2
  mark x := (v.single x.1).mark x.2

theorem Sensor.variation_joint {t : Table} {i : t.I} (v : Sensor t i) (m : ℕ) :
    v.variation m = v.joint.variation m + v.pair.variation m := by
  simp only [Sensor.variation, Reading.variation, Sensor.joint, sum_sigma]

namespace Table

def terminal (t : Table) : Reading where
  Ω := t.Ω
  atoms := t.atoms
  p := t.p
  q x := C (t.q x) * t.density x
  mark _ := 1

def Observed (t : Table) (P : Meet.Pair) (Z : P.Ω → ℝ) (m : ℕ) (F : ℝ) : Prop :=
  t.terminal.Observed P Z m ∧ ∀ i ∈ t.legs, ∃ v : Sensor t i,
    v.Bounded F ∧ v.joint.Observed P Z m ∧ v.pair.Observed P Z m

theorem Observed.raw {t : Table} {P : Meet.Pair} {Z : P.Ω → ℝ} {F ε : ℝ} {m : ℕ}
    (h : t.Observed P Z m F)
    (hv : Meet.Sparse.variation P.atoms P.p (fun x => P.q x * Z x) ≤ ε) :
    t.Raw m F (2*ε) := by
  have he := h.1.bound.trans hv
  constructor
  · have hpos := (t.terminal.variation_nonneg m).trans he
    simp only [Reading.variation, terminal, read_weight] at he
    exact he.trans (by linarith only [hpos])
  · intro i hi
    obtain ⟨v, hb, hl, hr⟩ := h.2 i hi
    refine ⟨v, hb, ?_⟩
    rw [Sensor.variation_joint, two_mul]
    exact add_le_add (hl.bound.trans hv) (hr.bound.trans hv)

end Table

variable {ι : Type*} {l : Filter ι} {a F : ι → ℝ} {H : ι → History}
    {z : ∀ s, Thread.Path (H s)} {t : ι → Table} {k B D : ℕ} {L U c : ℝ}

/-- Select one accuracy on the full path for all the raw observations
of the word. The resulting criterion is the single-leg criterion used
in stationary substitution. -/
theorem records (h : Meet.Sparse.Expansion l a H z k B) (ha : Meet.PositiveScale l a)
    (hu : 1 ≤ U) (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * Meet.window a s)
    (hs : ∀ᶠ s in l, (t s).Second U)
    (hi : ∀ j d, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j d (√(a s))⁻¹)
    (hc : 0 ≤ c) (hf : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (c * Meet.depth a D s))
    (ho : ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law (evaluation (z s) m) m (F s)) :
    Records l a t L U D c F := by
  refine ⟨hu, hl, hs, hi, hc, hf, fun A => ?_⟩
  filter_upwards [h.full ha (A+1)] with m hm
  filter_upwards [hm, ho m, ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with s hv he hp hh
  have hle : 2*a s^(A+1) ≤ a s^A := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (pow_nonneg hp.le _) (by linarith only [hh])
  obtain ⟨h₁, h₂⟩ := he.raw hv
  refine ⟨h₁.trans hle, fun i hmem => ?_⟩
  obtain ⟨v, hb, hv⟩ := h₂ i hmem
  exact ⟨v, hb, hv.trans hle⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
