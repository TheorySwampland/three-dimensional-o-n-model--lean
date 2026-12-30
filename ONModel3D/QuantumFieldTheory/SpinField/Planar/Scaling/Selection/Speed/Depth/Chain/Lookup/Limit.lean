module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Fixed restarts have magnetic limits. The geometric estimate on the
actual chain makes their common stationary table the table of the
uninterrupted observations at the same visiting filter. -/

public section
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
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

open Reference
open Thermal.Exclusion.Wall.Prediction (pin)

variable [MeasurableSingletonClass A] {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

theorem Rule.limit (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hc : (joint hν S p μ c).NeBot)
    (hm : 0 < m) (L : ℕ) [(axis ν S p μ m L).NeBot]
    (hs : ∀ k : ℕ, Tendsto (fun n => n-k) (axis ν S p μ m L) (axis ν S p μ m L))
    (ha : ∀ᶠ n in axis ν S p μ m L, accepted ν g m z t L n) :
    let K := Lookup.channel ψ f g m z U
    let q₀ := (Tagged.reader h ψ freq).sensor.draw (μ.map (fun ω => c.val • ω))
    ∃ T : Table (A × Tag.Bits), ∀ V v,
      Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) V v)
        (axis ν S p μ m L) (𝓝 (T V v)) ∧
      Tendsto (fun k => entries (K.push^[k] q₀) V v) atTop (𝓝 (T V v)) := by
  intro K q₀
  let Y := fun (N : ℕ) (v : Word (A × Tag.Bits) N) (n k : ℕ) =>
    (masked hν hS h hψ (fun i => n-k ≤ i) freq g m z U L n).mass ν v
  refine restart_table (x := letters hν S h ψ freq g m z t U L)
    (y := fun k => K.push^[k] q₀) (Y := Y) ?_ ?_
  · intro N v k
    exact report_restart_limit hν hS hp hμ hc (Tagged.regular h ψ freq)
      (Tagged.tight h freq hψ) hm (K := K) (Lookup.interior ψ f g m z U) L k (hs k) N v
  obtain ⟨H,hH,hpin⟩ := pin Current.bounded_twist
  intro N
  refine ⟨fun k => (box N).card * Real.sqrt H * Tagged.allowance k,?_,?_⟩
  · simpa only [mul_zero] using
      Tagged.summable_allowance.tendsto_atTop_zero.const_mul ((box N).card * Real.sqrt H)
  intro v k
  let l := axis ν S p μ m L
  have hk : ∀ᶠ n in l, k ≤ n := (eventually_ge_atTop k).filter_mono inf_le_left
  have all : ∀ᶠ n in l, ∀ j ∈ Finset.range (k+1), accepted ν g m z t L (n-j) :=
    (eventually_all_finset _).mpr fun j _ => (hs j).eventually ha
  filter_upwards [hk,all] with n hn hall
  refine u.restart hH hpin hn ?_ N v
  intro i hi hi'
  simpa only [Nat.sub_sub_self hi'.le] using hall (n-i) (Finset.mem_range.mpr (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
