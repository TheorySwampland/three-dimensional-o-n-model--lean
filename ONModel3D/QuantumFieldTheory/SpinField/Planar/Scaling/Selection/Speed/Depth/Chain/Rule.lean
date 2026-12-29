module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Repeated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Geometric
import Mathlib.Tactic.Linarith

/-! The same physical rule both preserves the reporting budget and
contracts any two histories at every common allowed step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction (freeCube)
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


def accepted (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : J → RealTest)
    (m : ℕ) (z t : ℝ) (L n : ℕ) : Prop :=
  Tag.Ready ν (1/2) 2 g m z t (radius m L n)

structure Rule (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq δ τ : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) : Prop where
  contracts : Contracts ν ψ f R e freq δ g m z t
  calibrated : ∀ L : ℕ, ∀ P : ℕ → Prop, (∀ n, P n → accepted ν g m z t L n) →
    ∀ n : ℕ, let W := masked hν hS h hψ P freq g m z t L n
      Tag.Aligned (radius m L n) W.read ∧
      Tag.Match ν (min d (min τ δ)) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n))

theorem rules (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀,
    ∃ δ > (0:ℝ), ∀ τ T : ℝ, 0 < τ → 0 < T →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
      ∀ {J : Type} [Fintype J] (g : J → RealTest), ∀ᶠ m : ℕ in atTop,
        Rule hν hS h hψ freq δ τ g m ((width m:ℝ)^Δ) t := by
  obtain ⟨u,hu,hh⟩ := contract hν h₀ hn hΔ f R e h.analytic h.channel_stable
  obtain ⟨v,hv,hv'⟩ := calibration hν hS h hψ h₀ hn hΔ
  refine ⟨min u v,lt_min hu hv,fun freq hf => ?_⟩
  obtain ⟨δ,T₀,hδ,hT₀,hc⟩ := hh freq ⟨hf.1,hf.2.trans (min_le_left _ _)⟩
  refine ⟨δ,hδ,fun τ T hτ hT => ?_⟩
  obtain ⟨t,ht,ht₁,ht₂,hh'⟩ := hv' freq hf.1 (hf.2.trans (min_le_right _ _))
    (min τ δ) (min T T₀) (lt_min hτ hδ) (lt_min hT hT₀)
  refine ⟨t,ht,ht₁,ht₂.trans (min_le_left _ _),?_⟩
  intro J _ g
  filter_upwards [hc t ⟨ht,ht₂.trans (min_le_right _ _)⟩ g,hh' g] with m h₁ h₂
  exact ⟨h₁,h₂⟩

variable (u : Rule hν hS h hψ freq δ τ g m z t) {P Q : ℕ → Prop}

include u in
theorem Rule.admissible (hP : ∀ n, P n → accepted ν g m z t L n) (n : ℕ) :
    Admissible ν ψ e freq δ (masked hν hS h hψ P freq g m z t L n) := by
  obtain ⟨ha,hb⟩ := u.calibrated L P hP n
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (radius m L n)
  exact ⟨ha,masked_repeated hν hS h hψ P freq g m z t L n,
    hi.bound ((hb.global 0).trans ((min_le_right _ _).trans (min_le_right _ _))) 0⟩

omit [MeasurableSpace A] in
theorem square_le {l : ℕ} (P Q : Sensor A 0 l) : square P Q ≤ 4 := by
  have hb := ((P.distance_test Q 0).mul (P.distance_test Q 0)).mean
    (freeCube (reference l)).toMeasure
  exact (le_abs_self _).trans (by simpa only [square,sq,show (2:ℝ)*2 = 4 by norm_num] using hb)

include u in
theorem Rule.compare (hP : ∀ n, P n → accepted ν g m z t L n)
    (hQ : ∀ n, Q n → accepted ν g m z t L n) {a k : ℕ}
    (hs : ∀ i, a ≤ i → i < a+k → P i ∧ Q i) :
    square (masked hν hS h hψ P freq g m z t L (a+k))
      (masked hν hS h hψ Q freq g m z t L (a+k)) ≤ Tagged.allowance k ^ 2 := by
  induction k with
  | zero =>
    rw [Tagged.allowance,pow_zero,mul_one,show (2:ℝ)^2 = 4 by norm_num]
    exact square_le _ _
  | succ k ih =>
    obtain ⟨hp,hq⟩ := hs (a+k) (by omega) (by omega)
    have hh := u.contracts (hP _ hp) (u.admissible hP (a+k)) (u.admissible hQ (a+k))
    rw [← add_assoc,Tagged.allowance_next]
    simp only [masked,report,hp,hq,↓reduceIte,Tagged.Omit.rule]
    exact hh.trans (div_le_div_of_nonneg_right (ih (fun i hi hi' => hs i hi (by omega)))
      (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
