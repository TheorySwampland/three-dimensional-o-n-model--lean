module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Transverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Reserve

/-! The two heat channels and their Gram identity on the
specified law. Only the component perpendicular to the dipole
is tested for cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step)
open NonGaussian (betaChi)
open Crossing (Spectrum)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {μ : Spectrum} {E : Type}
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν S f u Q)
    (r : Bond.Radial Q Δ μ) (valid : Option E → Prop)
    (Y : Option E → Magnetic r.K Δ)
    (hy : ∀ a, Y a ∈ realSpan r.K Δ)
    (hz : ∀ a, Balanced (pair i).2 (Y a))
include hν hf hb ht h hy hz

theorem odd_channel :
    ∃ A : Neutral.Channel valid, ∀ n ≥ 1, ∀ a b, step n * A.gram n a b =
      (step (n-1)^Δ)⁻¹ * ⟪deviation i (Y a),
        flow (magneticExtension r.K) Δ (step (n-1)) (deviation i (Y b))⟫_ℝ := by
  have hg := geometry hν hf hb h r
  have hs := real_sector hν hS hf h.cluster r hg (full hν hf hb h.cluster r)
  obtain ⟨_,_,hC⟩ := Sphere.count hν hf hb ht
  have h₀ : 0 < Δ := by linarith only [r.lower]
  have hΔ : Δ < 1 := by linarith only [r.upper]
  have hd := hg.descendant (hC h r (Δ+1)).1 h₀ hΔ hs
  obtain ⟨v,_,he,hv,hv'⟩ := hd (pair i).1
  obtain ⟨w,hw,he',_,hw'⟩ := hd (pair i).2
  let X a := Real.exp (1/2) • deviation i (Y a)
  have hx (a) : X a ∈ sector (Δ+1) v := Submodule.smul_mem _ _
    (hg.filtered h₀ (pair_ne i).1 (pair_ne i).2 (pair_lt i).ne
      (hy a) (hz a) he hv' hw he' hw')
  have hp : 0 ≤ Δ+1 := by positivity
  refine ⟨channel hg.conformal hg.bounded he hp hv valid X hx,fun n hn a b => ?_⟩
  rw [channel_gram]
  exact reserve_odd n hn _ _

theorem channels :
    ∃ A B : Neutral.Channel valid, ∀ n ≥ 1, ∀ a b,
      let T := flow (magneticExtension r.K) Δ (step (n-1))
      (step (n-1)^Δ)⁻¹ * ⟪Y a,T (Y b)⟫_ℝ = A.gram n a b + step n * B.gram n a b ∧
      (step (n-1)^Δ)⁻¹ * ⟪Y a,T (flip r.K Δ i (Y b))⟫_ℝ =
        A.gram n a b - step n * B.gram n a b := by
  have hg := geometry hν hf hb h r
  obtain ⟨A,ha⟩ := plus hν hf hb h r valid (fun a => mean i (Y a))
    (fun a => hg.mean_mem (hy a) i)
  obtain ⟨B,hb'⟩ := odd_channel hν hf hb ht h r valid Y hy hz
  refine ⟨A,B,fun n hn a b => ?_⟩
  have hs := hg.separate (step_unit (n-1)) i (Y a) (Y b)
  dsimp only at hs ⊢
  rw [ha,hb' n hn,hs.1,hs.2,mul_add,mul_sub]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
