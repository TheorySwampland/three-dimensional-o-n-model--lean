module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Vector

/-! The initial harmonic readings, their two signed marker bits and
any finite resampling of a terminal table use only finitely many modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Selection.Letter.Period.Magnetic (Trig Trigonometric)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

open Recovery.Letter
open Recovery.Letter.Harmonic (trial estimate gain bits rule)

theorem coin (e : Tag.Gain) (t : ℝ) (i : I) (b : Bool) :
    Trig (fun x : I → ℝ => (e.coin (t * x i)).mass b) := by
  simp only [Tag.Gain.coin, div_eq_mul_inv]
  exact times (plus (constant 1) (times (constant _) (times (constant _) (sine t i)))) (constant _)

theorem sample [DecidableEq J] (p : J → I) (n : ℕ) (s : ℝ) (y : Fin n → J → Bool) :
    Trig (fun x : I → ℝ => (trial n s (x ∘ p)).mass y) := by
  simp only [trial, bits, Law.array, Function.comp_apply]
  exact product _ fun j => product _ fun i => coin gain s (p i) (y j i)

theorem sampled [DecidableEq J] (p : J → I) (T : (J → ℝ) → Law A) (n : ℕ) (s : ℝ) :
    Trigonometric (fun x : I → ℝ => rule T n s (x ∘ p)) := by
  intro a
  simp only [rule, Law.bind_mass, Law.mean]
  exact total _ fun y => times (sample p n s y) (constant ((T (estimate s y)).mass a))

theorem harmonic [DecidableEq I] (T : (I → ℝ) → Law A) (n : ℕ) (s : ℝ) :
    Trigonometric (rule T n s) :=
  sampled id T n s

theorem marked [DecidableEq I] (T : Tag.Vector I → Law A) (n : ℕ) (s : ℝ)
    (e : Tag.Gain) (t : ℝ) : Trigonometric (Tag.channel e (rule T n s) t) := by
  intro a
  have hp := sampled (fun i : I × Fin 2 => (some i.1, i.2)) T n s a.1
  have hb : Trig (fun x : Tag.Vector (Option I) => (e.law t (Tag.extra x)).mass a.2) := by
    simp only [Tag.Gain.law, Law.array, Tag.extra]
    exact product _ fun j => coin e t (none,j) (a.2 j)
  simp only [Tag.channel, Tag.Gain.response, Law.pair, Tag.Gain.mix]
  exact times (plus (times (constant (1-e.val)) hp)
    (constant (e.val * (rule T n s 0).mass a.1))) hb
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
