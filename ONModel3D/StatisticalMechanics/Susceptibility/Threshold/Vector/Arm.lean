module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Sharp
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Signal
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Scalar

/-! On a fixed multiple of the inner mesh the two signed magnetic
points implement the centered directional difference exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Dose.Leg
open Dose.Neutral.Dipole (vacuum)
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u s : ℕ → ℕ} {p : Ultrafilter ℕ} {t : Spacing} {M : ℝ}
    {X : ℕ → Bond.Observable} {x : Read.space Q (dimension f Q)}

theorem arm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hu : ∀ i, u i = 2*s i) (hs : Tendsto s (p : Filter ℕ) atTop)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (ho : Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit X x)
    (ht : 6 ≤ t.val) (j : Fin 3) (d c : ℝ) (b : Bool)
    (hfix : flip (normalizedKernel Q) (dimension f Q) (pair j).1 x = x)
    (hX : ∀ᶠ i in p, Direction.moment ν 8 (Determinant.predict betaChi
      (box (s i/4-1)) (X i - coefficient (dimension f Q) d c b • 1)) ≤ M) :
    Atomic.Observed ν hS f Q (dimension f Q) h.pos p t
      (fun i => Pairing.arm ν (X i) j (s i) b (coefficient (dimension f Q) d c b) 0)
      (signal (residual j x d c b) (ratio t).val) := by
  let Δ := dimension f Q
  let K := normalizedKernel Q
  let a := coefficient Δ d c b
  let U := fun i => X i - a • (1 : Bond.Observable)
  let y := x - a • vacuum K Δ
  let v : Bool → ℕ → Site := fun o i => signed o (Pi.single j (s i:ℤ))
  let W := fun (o : Bool) (i : ℕ) => U i * Pairing.leg ν (s i) (v o i) 0
  let V := signedPoint y t j
  obtain ⟨_,r,hr,g,_⟩ := Primary.primary hν hS hf hQ
  have hU : ∀ᶠ i in p, DependsOn (U i) (box (s i/8) : Set Site) := by
    filter_upwards [hx] with i hi
    intro σ τ hστ
    simp only [U,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,hi hστ]
  have hW (o : Bool) : Atomic.Observed ν hS f Q Δ h.pos p t (W o) (V o) := by
    refine sharp hν hS hf hQ h hk r g hr hu hs hU hX
      (subtract hν hS hf hQ h hk ho a) ht (radius_signed j o) (v := v o) ?_
      (fun i => Kelvin.signed_position (h.pos i) (hu i) j o)
    intro i
    cases o <;> simp [v,signed,Pi.norm_single]
  have hm := signed_identity r g (Bond.cluster_wick hν hS hf hQ.1) t j
  rw [hr] at hm
  have he : (if b then (1/2:ℝ) • (V true - V false) else V true) =
      signal (residual j x d c b) (ratio t).val := hm x hfix d c b
  rw [← he]
  have hY : (fun i => Pairing.arm ν (X i) j (s i) b a 0) =
      (if b then (fun i => (1/2:ℝ) • (W true i - W false i)) else W true) := by
    cases b
    · rfl
    funext i
    simp only [Pairing.arm,ite_true,mul_smul_comm,mul_sub]
    rfl
  change Atomic.Observed ν hS f Q Δ h.pos p t
    (fun i => Pairing.arm ν (X i) j (s i) b a 0) _
  rw [hY]
  split
  · exact ((hW true).sub (hW false)).smul (1/2:ℝ)
  · exact hW true

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
