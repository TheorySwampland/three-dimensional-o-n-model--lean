module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Speed

/-! Fixed box words suffice for every finite detector. The only
moving quantity in the word bound is the exact angular derivative
through the specified number of private updates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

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


open Asymptotics Reference
open Meet.Weight (actual)
variable [MeasurableSingletonClass A] {l : Filter ℕ} {w D : ℕ → ℝ}
    {p : RealTest} {c : Spacing}
    (u : Rule hν hS h hψ freq δ τ g m z t)
    (hδ : 0 < δ) (hτ : τ ≤ δ/2)
    (hw : Meet.PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (hs : Tendsto (Seed.ratio hν S p c ∘ radius m L) l (𝓝 1))

include u hδ hτ hw hc ha hs

theorem word_speed (hl : l ≤ atTop) (hp : p ≠ 0) (hm : 0 < m)
    {N : ℕ} (v : Word (A × Tag.Bits) N)
    (hd : let K := Mask.update ψ f R e freq g m z t
      let ℓ := Real.log (width m)
      let T := Speed.time (Real.log (width L)) ℓ
      ∃ C ≥ (0:ℝ), ∀ᶠ n in l, ∀ x ∈ Set.Icc (T n) (T (n+1)),
        let k := actual w D n
        |wordDerivative ν S p c ψ (R 0) e freq K k (x-ℓ*k) v| ≤ C*w n) :
    let Z := letters hν S h ψ freq g m z t L
    (fun n => entries (Z (n+1)) (box N) v - entries (Z n) (box N) v) =O[l] w := by
  intro Z
  let T : Detector (A × Tag.Bits) ℝ := ⟨box N,fun y => if y = v then 1 else 0⟩
  have ht (q : Letters (A × Tag.Bits)) : T.read q = entries q (box N) v := by
    simp [T,Detector.read,Detector.eval,smul_eq_mul]
  simp_rw [← ht]
  apply Seed.speed u hδ hτ hw hc ha hs hm T
  obtain ⟨C,hC,hbound⟩ := hd
  refine ⟨C,hC,?_⟩
  have hlate := Seed.late hw hc hl (Real.log (width L)) (log_width hm)
    (Observation.eventually_pos hν hS hp)
  obtain ⟨h₁,h₂,_⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [hlate,hbound,(h₁.trans h₂).bound one_pos,hw.large]
    with n hn hb hk hlarge x hx
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs] at hk
  have hk' : 0 < actual w D n := Nat.one_le_cast.mp (hlarge.trans ((le_abs_self _).trans hk))
  simp_rw [ht]
  exact ⟨_,curve_deriv hS p c ψ f R h.continuous e freq g m z t hk' (hn x hx.1) v,
    (Real.norm_eq_abs _).trans_le (hb x hx)⟩

theorem speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hl : l ≤ atTop) (hp : p ≠ 0) (hm : 0 < m)
    (hd : let K := Mask.update ψ f R e freq g m z t
      let ℓ := Real.log (width m)
      let T := Speed.time (Real.log (width L)) ℓ
      ∀ N (v : Word (A × Tag.Bits) N), ∃ C ≥ (0:ℝ),
        ∀ᶠ n in l, ∀ x ∈ Set.Icc (T n) (T (n+1)),
        let k := actual w D n
        |wordDerivative ν S p c ψ (R 0) e freq K k (x-ℓ*k) v| ≤ C*w n)
    (T : Detector (A × Tag.Bits) E) :
    let Z := letters hν S h ψ freq g m z t L
    (fun n => T.read (Z (n+1)) - T.read (Z n)) =O[l] w :=
  detector_bigO T fun N v => word_speed u hδ hτ hw hc ha hs hl hp hm v (hd N v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
