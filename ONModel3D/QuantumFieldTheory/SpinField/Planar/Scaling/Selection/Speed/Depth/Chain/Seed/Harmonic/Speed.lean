module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Speed

/-! The adjacent speed estimate for the true chain requires a
response bound only for one fixed finite trigonometric entrance.
The propagated signed derivative includes the moving centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Match Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)
open Asymptotics Reference
open Thermal.Exclusion.Wall.Prediction (pin)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ : ℝ} {p : RealTest} {μ : FieldLaw 2}
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem harmonic_speed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (freq : ℝ) (hδ : 0 < δ) :
    ∃ (c : Spacing) (u : ℕ) (s : ℝ), 0 < u ∧ 0 < s ∧
    ∀ {J : Type} [Fintype J] {g : J → RealTest} {m : ℕ} {z t τ : ℝ},
      Rule hν hS h hψ freq δ τ g m z t → τ ≤ δ/2 →
      ∀ {b : Spacing}, (joint hν S p μ b).NeBot → 0 < m →
      (∀ᶠ L in joint hν S p μ b, Tag.Ready ν (1/2) 2 g m z t L) →
      ∀ L : ℕ, ∀ {w D : ℕ → ℝ}, Meet.PositiveScale (axis ν S p μ m L) w →
      Common (axis ν S p μ m L) w D →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        (T : Detector (A × Tag.Bits) X),
      let K := Tagged.Omit.channel ψ f R e freq g m z t
      let Q := response ν S p c (Tag.tests ψ f) (Tag.channel e (trial R u s) freq)
      let ℓ := Real.log (width m)
      let t₀ := Speed.time (Real.log (width L)) ℓ
      let Z := letters hν S h ψ freq g m z t L
      (∃ C ≥ (0:ℝ), ∀ᶠ n in axis ν S p μ m L, ∀ x ∈ Set.Icc (t₀ n) (t₀ (n+1)),
        let k := Meet.Weight.actual w D n
        ‖T.eval (K.advance^[k] (Q (x-ℓ*k)))‖ ≤ C*w n) →
      (fun n => T.read (Z (n+1)) - T.read (Z n)) =O[axis ν S p μ m L] w := by
  obtain ⟨c,u,s,hu,hs,hbase⟩ := harmonic hν hS hp hμ h hψ freq hδ
  refine ⟨c,u,s,hu,hs,?_⟩
  intro J _ g m z t τ hK hτ b hb hm hr L w D hw hD X _ _ T K Q ℓ t₀ Z hd
  let l := axis ν S p μ m L
  let B := trial R u s
  let U := Meet.Restart.Vector.reader (Tag.tests ψ f) (Tag.channel e B freq)
    (Tag.channel_continuous e B freq (trial_continuous R u s))
  let k := Meet.Weight.actual w D
  let Y := initial ν S (scale ν S p c) U m L
  have he (j : ℕ) : (fun n => T.read (Z (n+j)) - T.read (fresh K Y (k n) (n+j))) =O[l] w := by
    apply detector_bigO T
    intro N v
    simpa only [pow_one] using hbase hK hτ hb hm hr L hw hD j N v 1
  have hk : ∀ᶠ n in l, k n ≤ n :=
    (segment hw hD (Eventually.of_forall fun _ => trivial) 0).mono fun _ h => h.1
  have hv : (fun n => T.read (fresh K Y (k n) (n+1)) - T.read (fresh K Y (k n) n))
      =O[l] w := by
    refine increment_bound hS p c U K T L hm hk ?_
    obtain ⟨C,hC,hbound⟩ := hd
    refine ⟨C,hC,?_⟩
    have hlate := late hw hD (show l ≤ atTop from inf_le_left)
      (Real.log (width L)) (log_width hm) (Observation.eventually_pos hν hS hp)
    filter_upwards [hlate,hbound] with n hn hab x hx
    exact ⟨_,curve_derivative hS c (Tag.tests ψ f) (Tag.channel e B freq)
      (Tag.channel_continuous e B freq (trial_continuous R u s))
      (Tag.channel_analytic e B freq (trial_analytic R u s)) K (k n) T (hn _ hx.1),hab x hx⟩
  refine (((he 1).sub (he 0)).add hv).congr_left fun n => ?_
  simp only [Nat.add_zero]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
