module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Joint

/-! Use the same terminal probabilities for calibration, comparison
of two histories and the signed estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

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
    {ε d δ τ freq z t Δ η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

/-- Physical restart estimates at all radii and all allowed updates. -/
structure Rule (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq δ τ : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) : Prop where
  contracts : Contracts ν ψ f e freq δ g m z t (1/4) D
  calibrated : ∀ L : ℕ, ∀ P : ℕ → Prop, (∀ n, P n → accepted ν g m z t L n) →
    ∀ n : ℕ, let W := masked hν hS h hψ P freq g m z D L n
      Tag.Aligned (radius m L n) W.read ∧
      Tag.Match ν (min d (min τ δ)) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n))

structure Joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq δ τ : ℝ) (g : J → RealTest) (m : ℕ) (z t η : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) : Prop where
  rule : Rule hν hS h hψ freq δ τ g m z t D
  signed : Signed.Shrinks ν ψ f e freq δ g m z t η D

variable (u : Rule hν hS h hψ freq δ τ g m z t D) {P Q : ℕ → Prop}

include u in
theorem Rule.admissible (hP : ∀ n, P n → accepted ν g m z t L n) (n : ℕ) :
    Admissible ν ψ e freq δ (masked hν hS h hψ P freq g m z D L n) := by
  obtain ⟨ha,hb⟩ := u.calibrated L P hP n
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (radius m L n)
  exact ⟨ha,masked_repeated hν hS h hψ P freq g m z D L n,
    hi.bound ((hb.global 0).trans ((min_le_right _ _).trans (min_le_right _ _))) 0⟩

include u in
theorem Rule.compare (hP : ∀ n, P n → accepted ν g m z t L n)
    (hQ : ∀ n, Q n → accepted ν g m z t L n) {a k : ℕ}
    (hs : ∀ i, a ≤ i → i < a+k → P i ∧ Q i) :
    square (masked hν hS h hψ P freq g m z D L (a+k))
      (masked hν hS h hψ Q freq g m z D L (a+k)) ≤ Tagged.allowance k ^ 2 := by
  induction k with
  | zero =>
    rw [Tagged.allowance,pow_zero,mul_one,show (2:ℝ)^2 = 4 by norm_num]
    exact square_le _ _
  | succ k ih =>
    obtain ⟨hp,hq⟩ := hs (a+k) (by omega) (by omega)
    have hh := u.contracts (hP _ hp) (u.admissible hP (a+k)) (u.admissible hQ (a+k))
    rw [← add_assoc,Tagged.allowance_next]
    simp only [masked,report,hp,hq,↓reduceIte,Lookup.rule]
    refine hh.trans ?_
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (ih (fun i hi hi' => hs i hi (by omega))) (by norm_num)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
