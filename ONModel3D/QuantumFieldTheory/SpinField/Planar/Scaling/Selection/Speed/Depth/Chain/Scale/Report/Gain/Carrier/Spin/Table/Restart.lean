module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Restart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Mass
import Mathlib.Tactic.Positivity

/-! The restarted sensor reads the finite field iterate at the last
scale. Its word weights approximate the actual sensor in mean, so the
estimate also works against a bounded function of the same spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Filter Finset MeasureTheory NonGaussian Critical Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine)
open Meet.Restart
open Thermal.Exclusion.Wall.Prediction (Pin)
open Selection.Letter.Packet.Field (probability adjusted push_iterate factor)
open UniqueCFT.Report (Law)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L a k N : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

omit [Fintype J] in
private theorem segment_read (P : ℕ → Prop) (L a k : ℕ) (σ : SpinConfiguration 2)
    (hs : ∀ i, a ≤ i → i < a + k → P i) :
    (Lookup.masked hν hS h hψ P freq g m z D L (a + k)).read σ =
      (Tree.push (Lookup.update ψ f g m z D))^[k]
        ((Lookup.masked hν hS h hψ P freq g m z D L a).read σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : P (a + k) := hs _ (by omega) (by omega)
    change (Lookup.masked hν hS h hψ P freq g m z D L ((a + k) + 1)).read σ = _
    simp only [Lookup.masked, Chain.report, hstep, ↓reduceIte, Lookup.rule,
      Function.iterate_succ_apply']
    exact congrArg (Tree.push _) (ih fun i hi hu => hs i hi (by omega))

private theorem restarted (Δ : ℝ) (v : Word (A × Tag.Bits) N) (σ : Ω)
    (ha : ∀ j, a ≤ j → j < a+k → accepted ν g m z t L j) :
    let K := Lookup.channel ψ f g m z D
    let U := Tagged.reader h ψ freq
    let P := fun j => a ≤ j ∧ accepted ν g m z t L j
    (Lookup.masked hν hS h hψ P freq g m z D L (a+k)).weight v σ =
      probability ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U) (box N) v
        (factor ν Δ m k (Chain.radius m L a) • Sphere.sample ν S (Chain.radius m L (a+k)) σ) := by
  intro K U P
  have h₁ : Lookup.masked hν hS h hψ P freq g m z D L a =
      Meet.Restart.sensor (Tagged.tight h freq hψ) hS (boxUnit hν) (Chain.radius m L a) := by
    cases a with
    | zero => rfl
    | succ a => simp only [P,Lookup.masked,Chain.report,Nat.not_succ_le_self,false_and,↓reduceIte]
  have h₂ := segment_read (h := h) (hν := hν) (hS := hS) (hψ := hψ) (freq := freq)
    (g := g) (m := m) (z := z) (D := D) P L a k σ (fun i hi hi' => ⟨hi,ha i hi hi'⟩)
  have h₃ := push_iterate (K := K) (Lookup.interior ψ f g m z D) hν hS (Tagged.tight h freq hψ)
    Δ k (Chain.radius m L a) σ
  dsimp only [K] at h₃
  rw [Lookup.rule,adjusted,Spin.Joint.grow] at h₃
  rw [h₁,h₃] at h₂
  exact congrArg (fun p : Site → Law (A × Tag.Bits) => ∏ i : ↥(box N), (p i.val).mass (v i)) h₂

theorem restart_control (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) {H : ℝ}
    (hH : 0 < H) (hpin : Pin H) (Δ : ℝ) (v : Word (A × Tag.Bits) N) {n : ℕ} (hk : k ≤ n)
    (ha : ∀ j, n-k ≤ j → j < n → accepted ν g m z t L j) :
    let K := Lookup.channel ψ f g m z D
    let U := Tagged.reader h ψ freq
    let P := accepted ν g m z t L
    let W := Lookup.masked hν hS h hψ P freq g m z D L n
    (∫ σ, |W.weight v σ - probability ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U) (box N) v
      (factor ν Δ m k (Chain.radius m L (n-k)) • Sphere.sample ν S (Chain.radius m L n) σ)| ∂ν.toMeasure)
        ≤ (box N).card * Real.sqrt H * Tagged.allowance k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at ha ⊢
  intro K U P W
  let P' := fun j => a ≤ j ∧ P j
  let V := Lookup.masked hν hS h hψ P' freq g m z D L (a+k)
  have hs := u.compare (P := P) (Q := P') (a := a) (k := k) (fun _ he => he) (fun _ he => he.2)
    (fun j hj hj' => ⟨ha j hj hj',hj,ha j hj hj'⟩)
  have he (σ : Ω) : V.weight v σ =
      probability ((Selection.Letter.Packet.Sensor.step Δ K)^[k] U) (box N) v
        (factor ν Δ m k (Chain.radius m L a) • Sphere.sample ν S (Chain.radius m L (a+k)) σ) :=
    restarted (h := h) (hν := hν) (hS := hS) (hψ := hψ) (freq := freq) (D := D) Δ v σ ha
  have hi (i : ↥(box N)) (_ : i ∈ univ) := distance_integrable ν W V i.val
  simp_rw [← he]
  refine (integral_mono (((W.weight_test v).integrable ν.toMeasure).sub
    ((V.weight_test v).integrable ν.toMeasure)).abs (integrable_finsetSum _ hi)
      (weight_distance W V v)).trans ?_
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (g := fun _ => Real.sqrt H * Tagged.allowance k) fun i _ => ?_).trans_eq ?_
  · exact Chain.distance_le hν hH hpin (Lookup.masked_repeated hν hS h hψ P freq g m z D L (a+k))
      (Lookup.masked_repeated hν hS h hψ P' freq g m z D L (a+k)) (by unfold Tagged.allowance; positivity)
      hs i.val
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
