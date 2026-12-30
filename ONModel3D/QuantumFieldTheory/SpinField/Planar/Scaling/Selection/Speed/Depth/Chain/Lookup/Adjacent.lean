module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Global
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Adjacent field reports for the same physical update at a nearby
conformal cluster point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine)
open Meet.Restart
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

omit [Fintype J] in
private theorem segment_read (P : ℕ → Prop) (L a k : ℕ) (σ : SpinConfiguration 2)
    (hs : ∀ i, a ≤ i → i < a + k → P i) :
    (masked hν hS h hψ P freq g m z D L (a + k)).read σ =
      (Tree.push (Lookup.update ψ f g m z D))^[k]
        ((masked hν hS h hψ P freq g m z D L a).read σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : P (a + k) := hs _ (by omega) (by omega)
    change (masked hν hS h hψ P freq g m z D L ((a + k) + 1)).read σ = _
    simp only [masked, Chain.report, hstep, ↓reduceIte, Lookup.rule,
      Function.iterate_succ_apply']
    exact congrArg (Tree.push _) (ih fun i hi hu => hs i hi (by omega))

theorem adjacent_bound (u : Rule hν hS h hψ freq δ τ g m z t D)
    {l : Filter ℕ} {H : ℝ} (hH : 0 < H) (hpin : Pin H)
    (hready : ∀ k, ∀ᶠ L in l, Tag.Ready ν (1/2) 2 g m z t ((combine m)^[k] L))
    (n : ℕ) :
    ∀ᶠ L in l,
      (∫ σ, Meet.Restart.distance (Symmetry.row h ψ freq g m z D L (n + 1))
        (Symmetry.row h ψ freq g m z D (combine m L) n) 0 σ ∂ν.toMeasure)
        ≤ Real.sqrt H * Tagged.allowance (n + 1) := by
  filter_upwards [(eventually_all_finset (Finset.range (n + 2))).mpr fun i _ => hready i] with L hL
  let P (i : ℕ) := i < n + 2
  let Q (i : ℕ) := 1 ≤ i ∧ P i
  have hP (i : ℕ) (hi : P i) : accepted ν g m z t L i := by
    rw [accepted, radius_iterate]
    exact hL i (Finset.mem_range.mpr hi)
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i < 1 + (n + 1)) : P i ∧ Q i := by
    have hlt : P i := by unfold P; omega
    exact ⟨hlt, hi, hlt⟩
  have hsq := u.compare (P := P) (Q := Q) hP (fun i hi => hP i hi.2) hs
  have hb := Seed.global_le hν hH hpin (show 0 ≤ Tagged.allowance (n + 1) by
    unfold Tagged.allowance
    positivity) hsq
  have hPread (σ : SpinConfiguration 2) :
      (masked hν hS h hψ P freq g m z D L (1 + (n + 1))).read σ =
        (Symmetry.row h ψ freq g m z D L (n + 1)).read σ := by
    have h₀ : (masked hν hS h hψ P freq g m z D L 0).read σ =
        (Tag.ideal ν ψ f R h.continuous e freq L).read σ := by
      simp only [masked, Chain.report, Tagged.original hν hS h hψ freq]
    rw [show 1 + (n + 1) = n + 2 by omega, Symmetry.row, Tree.iterate_read, ← h₀]
    calc
      _ = (masked hν hS h hψ P freq g m z D L (0 + (n + 2))).read σ :=
        congrArg (fun j => (masked hν hS h hψ P freq g m z D L j).read σ)
          (Nat.zero_add (n + 2)).symm
      _ = _ := segment_read P L 0 (n + 2) σ fun i _ hi => by
        simpa only [Nat.zero_add] using hi
  have hQread (σ : SpinConfiguration 2) :
      (masked hν hS h hψ Q freq g m z D L (1 + (n + 1))).read σ =
        (Symmetry.row h ψ freq g m z D (combine m L) n).read σ := by
    have h₁ : (masked hν hS h hψ Q freq g m z D L 1).read σ =
        (Tag.ideal ν ψ f R h.continuous e freq (combine m L)).read σ := by
      have hq : ¬ Q 0 := by simp [Q]
      simp only [masked, Chain.report, hq, ↓reduceIte, Tagged.original hν hS h hψ freq, radius]
    rw [Symmetry.row, Tree.iterate_read, ← h₁]
    exact segment_read Q L 1 (n + 1) σ fun i hi hi' => (hs i hi hi').2
  refine (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))).trans hb
  simp only [Meet.Restart.distance, Sensor.distance, hPread σ, hQread σ]

variable {p : RealTest} {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}

theorem summable (u : Rule hν hS h hψ freq δ τ g m z t D)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hready : ∀ k, ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m z t ((combine m)^[k] L)) :
    let K := Lookup.channel ψ f g m z D
    let U := Tagged.reader h ψ freq
    ∀ a, Summable fun n : ℕ =>
      ∫ ω, |(((Letter.Packet.Sensor.step Δ K)^[n + 2] U).law ω).mass a -
        (((Letter.Packet.Sensor.step Δ K)^[n + 1] U).law ω).mass a|
        ∂(μ.map (fun ω => c.val • ω)).toMeasure := by
  intro K U a
  obtain ⟨H, hH, hpin⟩ := pin Current.bounded_twist
  have hs : Summable fun n => Real.sqrt H * Tagged.allowance (n + 1) :=
    ((summable_nat_add_iff 1).mpr Tagged.summable_allowance).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => Letter.Packet.Field.adjacent hν hS hp hμ hΔ hc (K := K)
      (Lookup.interior ψ f g m z D) (Tagged.tight h freq hψ) (Tagged.regular h ψ freq)
      n a (Real.sqrt H * Tagged.allowance (n + 1)) ?_) hs
  intro η hη
  filter_upwards [adjacent_bound u hH hpin hready n] with L hL
  simp only [K, Letter.Packet.Field.report, Lookup.rule, Tagged.original hν hS h hψ freq]
  exact hL.trans (le_add_of_nonneg_right hη.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
