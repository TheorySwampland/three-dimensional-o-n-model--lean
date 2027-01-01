module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Frequency

/-! Uniform comparison with the measured spin unit, before the final division by the observed pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Equator.Rigid (axialUnit axialUnit_exact)
open Critical.Interaction
open Recovery.Letter
variable {Z a P W E T c : ℝ} {i : Fin 2} {l' : ℕ}

open Filter
variable {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {q : Spacing}

structure Priced (hν : IsFreeBoundaryState betaChi ν)
    (Y : Fin 2 → Observable) (q : Spacing) (N r l : ℕ) (B η : ℝ) : Prop where
  estimate : ∃ L > (0:ℝ), 2*L⁻¹ ≤ B*((N:ℝ)/l) ∧
    ∀ x ∈ box r, ∀ i,
      let y := (axialUnit hν q).val • spinAt x i
      Good N (predict N y) B ∧ Good N (L⁻¹ • predict N (Y i) - predict N y) (B*η)

def Tariff (hν : IsFreeBoundaryState betaChi ν) (ψ : RealTest) (e : Tag.Gain)
    (ξ τ K α B : ℝ) (d : ℕ) :=
  ∀ {A : Type} [Fintype A] {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l),
    d ≤ l → Chain.Admissible ν ψ e ξ τ P →
    ∀ {N r : ℕ} {q : Spacing} {η : ℝ}, d*l ≤ N → 2*r ≤ N →
      N ≤ meshRadius q → (meshRadius q:ℝ) ≤ K*N →
      Single.gain α l N ≤ η → √((r:ℝ)/N) ≤ η →
      Priced hν (Tag.average P) q N r l B η

theorem priced (hν : IsFreeBoundaryState betaChi ν) (h : Growth ν α C)
    (hl : 1 ≤ l) (hn : 2 ≤ N) (hl' : l ≤ N) (hr : 2*r ≤ N)
    (ha : 0 < a) (hb : 0 < b) (hc : a ≤ b * leg ν l)
    (hW : (axialUnit hν q).val * leg ν N ≤ W)
    (hm : 0 < M) (hcenter : UniformCenter ν M)
    (hp : 0 ≤ P) (ht : 0 ≤ T) (Y : Fin 2 → Observable)
    (hf : ∀ i, Good N (predict N (Y i) - b • predict N (Single.spin i))
      (P * Single.price ν α l N))
    (hg : ∀ x ∈ box r, ∀ i, Good N (predict N (spinAt x i) - predict N (Single.spin i))
      (T * leg ν N * √((r:ℝ)/N)))
    (he : Single.gain α l N ≤ η) (he' : √((r:ℝ)/N) ≤ η)
    (h₁ : 2*C*W/a ≤ B) (h₂ : M*(C*3)*W ≤ B) (h₃ : 2*(W*P/a+W*T) ≤ B) :
    Priced hν Y q N r l B η := by
  let Z := (axialUnit hν q).val
  have hz : 0 < Z := (axialUnit hν q).property
  have hw := (mul_pos hz (leg_pos hν N)).le.trans hW
  have hC := h.constant_pos
  have hη := (sqrt_nonneg _).trans he'
  refine ⟨⟨b/Z,div_pos hb hz,(charge_price h ha hl hl' hb hz hc hW).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity)),?_⟩⟩
  intro x hx i y
  have h₄ := error hν hl (by omega) ha hb hz hc hW hp ht (hf i) (hg x hx i) he he'
  refine ⟨(direct_point h hcenter hm hn hr hx hz hW i).enlarge (by positivity) h₂,?_⟩
  rw [show predict N y = Z • predict N (spinAt x i) from scaled ..]
  exact h₄.enlarge (by positivity) (mul_le_mul_of_nonneg_right h₃ hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
