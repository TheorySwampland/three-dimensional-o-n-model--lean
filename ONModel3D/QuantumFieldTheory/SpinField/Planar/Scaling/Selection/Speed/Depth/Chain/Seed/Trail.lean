module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A new entrance normalization can be compared with the
calibrated report through an arbitrarily long accepted segment.
Each scale spends at most half of the admissible marker budget
on the inherited error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Thermal.Exclusion.Wall.Prediction (Pin)

def trail (hS : IsRawField S) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (b : Spacing → Spacing) (L n : ℕ) :=
  report P (Tagged.Omit.interior (ψ := ψ) (f := f) (R := R) (e := e)
    (freq := freq) (g := g) (m := m) (z := z) (t := t))
    (Tagged.tight h freq hψ) hS b L n

variable {P : ℕ → Prop} {b : Spacing → Spacing}

theorem shape (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (P : ℕ → Prop)
    (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (b : Spacing → Spacing) (L n : ℕ) :
    let W := trail hS h hψ P freq g m z t b L n
    Tag.Aligned (radius m L n) W.read ∧ Repeated (radius m L n) W.read := by
  have base (r : ℕ) := And.intro
    (calibrated hν hS h hψ freq b r).aligned (repeated hν hS h hψ freq b r)
  induction n with
  | zero => exact base L
  | succ n ih =>
    by_cases hn : P n
    · let W := trail hS h hψ P freq g m z t b L n
      simp only [trail,report,hn,↓reduceIte,Tagged.Omit.rule]
      exact ⟨Mask.updated ψ f R e freq g m z t (P := W) ih.1 0,
        ih.2.iterate (K := Mask.update ψ f R e freq g m z t) (fun _ => rfl) 0⟩
    simp only [trail,report,hn,↓reduceIte]
    exact base _

theorem contract (u : Rule hν hS h hψ freq δ τ g m z t)
    {H r₀ : ℝ} (hH : 0 < H) (hp : Pin H) (hr : 0 ≤ r₀)
    (hδ : Real.sqrt H*r₀ ≤ δ/2) (hτ : τ ≤ δ/2)
    (hP : ∀ n, P n → accepted ν g m z t L n) {a k : ℕ}
    (hi : square (masked hν hS h hψ P freq g m z t L a)
      (trail hS h hψ P freq g m z t b L a) ≤ r₀^2)
    (hs : ∀ i, a ≤ i → i < a+k → P i) :
    square (masked hν hS h hψ P freq g m z t L (a+k))
      (trail hS h hψ P freq g m z t b L (a+k)) ≤ (r₀*(1/2)^k)^2 := by
  induction k with
  | zero => simpa only [Nat.add_zero,pow_zero,mul_one] using hi
  | succ k ih =>
    have hh := ih (fun i hi hi' => hs i hi (by omega))
    have hn := hs (a+k) (by omega) (by omega)
    obtain ⟨ha,hrep⟩ := shape hν hS h hψ P freq g m z t b L (a+k)
    have hm := (u.calibrated L P hP (a+k)).2.mono
      ((min_le_right _ _).trans ((min_le_left _ _).trans hτ))
    have hδ' : Real.sqrt H * (r₀*(1/2)^k) ≤ δ/2 :=
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr
        (pow_le_one₀ (by norm_num) (by norm_num))) (Real.sqrt_nonneg _)).trans hδ
    have hq := admissible hν hH hp (by positivity) hδ' hm ha hrep hh
    have hc := u.contracts (hP _ hn) (u.admissible hP (a+k)) hq
    rw [← add_assoc]
    simp only [masked,trail,report,hn,↓reduceIte,Tagged.Omit.rule]
    refine hc.trans ((div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
    rw [pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
