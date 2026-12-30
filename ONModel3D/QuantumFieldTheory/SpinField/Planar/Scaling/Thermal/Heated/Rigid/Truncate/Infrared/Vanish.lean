module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Local.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Local.Shift

/-! A remote dipole with uniform power growth has vanishing response on every separated pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open NonGaussian.Bridge.Arm (readCharge)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {a b x y : ℕ → Site} {N : ℕ → ℝ}

theorem Scale.local_regular
    (hl : Regularity m.u m.β (fun i => response (m.law i) (a i) (b i) (N i))) :
    Regularity m.wide.u m.wide.β (fun i =>
      response (m.wide.law i) (a i-m.offset i) (b i-m.offset i) (N i)) := by
  have hh := hl.shift (k := 16) (z := m.offset) (.of_forall m.offset_box)
  have he : (fun i => shiftedRead (response (m.law i) (a i) (b i) (N i)) (m.offset i)) =
      fun i => response (m.law i) (a i-m.offset i) (b i-m.offset i) (N i) :=
    funext fun i => response_shift (m.rows i) _ _ _ _
  rw [he] at hh
  exact hh.enlarge (by decide : 1 ≤ (64:ℕ))

include hd

theorem Scale.local_zero (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : Regularity m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ i in atTop, x i ∈ box (12*m.u i) ∧ y i ∈ box (12*m.u i) ∧
      δ * m.u i ≤ ‖x i-y i‖) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun i =>
      m.unit r (k i)^2 * response (m.law (k i)) (a (k i)) (b (k i)) (N (k i))
        (Heat.cosine (dipole (x (k i)) (y (k i))))) atTop (𝓝 0) := by
  obtain ⟨v,w,k,hk,hz,ht⟩ := m.localize_limit hδ hx
  have hp' (i) : 0 < readCharge (m.law i) (dipole (a i-m.offset i) (b i-m.offset i)) := by
    rw [read_shift (m.rows i)]
    exact hp i
  have hv := (m.wide.reindex hk).moving_zero r hd (N := N ∘ k)
    (a := fun i => a (k i)-m.offset (k i)) (b := fun i => b (k i)-m.offset (k i))
    (y₁ := fun i => x (k i)-m.offset (k i)) (y₂ := fun i => y (k i)-m.offset (k i))
    (fun i => hN (k i)) (fun i => hp' (k i)) ((m.local_regular hl).reindex hk.tendsto_atTop) hz ht
  have hu := hv.div_const (((64:ℝ)^Δ)^2)
  rw [zero_div] at hu
  refine ⟨k,hk,hu.congr fun i => ?_⟩
  change m.wide.unit r (k i)^2 *
    response (m.law (k i)) (a (k i)-m.offset (k i)) (b (k i)-m.offset (k i)) (N (k i))
      (Heat.cosine (dipole (x (k i)-m.offset (k i)) (y (k i)-m.offset (k i)))) /
    ((64:ℝ)^Δ)^2 = _
  rw [m.wide_unit,response_recenter (m.rows (k i)),mul_pow,mul_assoc,mul_div_cancel_left₀]
  positivity

/-- The center and separation inside the observation cube may vary along the whole row. -/
theorem vanish (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (hl : Regularity m.u m.β (fun i => response (m.law i) (a i) (b i) (N i)))
    {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ᶠ i in atTop, x i ∈ box (12*m.u i) ∧ y i ∈ box (12*m.u i) ∧
      δ * m.u i ≤ ‖x i-y i‖) :
    Tendsto (fun i => m.unit r i^2 * response (m.law i) (a i) (b i) (N i)
      (Heat.cosine (dipole (x i) (y i)))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨f,_,hf⟩ := (m.reindex hj).local_zero r hd
    (a := a ∘ k ∘ j) (b := b ∘ k ∘ j) (x := x ∘ k ∘ j) (y := y ∘ k ∘ j)
    (N := N ∘ k ∘ j) (fun i => hN (k (j i))) (fun i => hp (k (j i)))
    (hl.reindex hj.tendsto_atTop) hδ (hj.tendsto_atTop.eventually hx)
  exact ⟨j ∘ f,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
