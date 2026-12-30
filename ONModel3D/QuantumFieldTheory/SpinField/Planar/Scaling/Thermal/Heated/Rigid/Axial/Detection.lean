module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Norm

/-! A reading vanishing on all moving magnetic words has vanishing
higher moment norm at the original record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open Length.Weak (level level_pos level_sq)
open Truncate.Probe (spin spin_continuous Small Spaced)
variable {v a : ℕ → ℕ} {δ ε N γ : ℝ} {d : ℕ}

structure Control (a : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ → Observable → ℝ) (γ : ℝ) : Prop where
  reader : ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, Reader (β i) (k*a i) (l i)
  power : Ground.Power a β l γ

theorem Control.cost (h : Control a m.β l γ) (hu : ∀ i, m.u i = 64*a i) : Cost m l γ := by
  constructor
  · filter_upwards [h.reader (2*64) (by decide)] with i hi
    rwa [hu,← mul_assoc]
  obtain ⟨C,hC,hb⟩ := h.power
  refine ⟨C * (64:ℝ)^γ,by positivity,fun k hk => ?_⟩
  filter_upwards [hb (k*64) (by omega)] with i hi
  rw [hu,← mul_assoc]
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (Nat.cast_nonneg k)
    (by norm_num : (0:ℝ) ≤ 64),mul_assoc,mul_comm,mul_left_comm] using hi

theorem Quiet.tested (hq : Quiet m r l) (hu : ∀ i, m.u i = 64*a i)
    (h : Control a m.β l γ) (ha : Tendsto a atTop atTop)
    (hm : Tendsto (fun n => (a n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0))
    (hε : 0 < ε) : ∀ᶠ i in atTop, Tested (l i) (a i) ε := by
  obtain ⟨C,hC,hb⟩ := h.power
  let N := C*((48:ℕ):ℝ)^γ
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨n,δ,θ,hδ,hθ,hd⟩ := Truncate.Probe.tested (by decide : 6 ≤ 128)
    (by decide) (div_pos hε hN)
  filter_upwards [ha.eventually hd,m.rows,h.reader 48 (by decide),hb 48 (by decide),
    hm.eventually_le_const hθ,hq.small hu (h.cost hu).reading hN hδ n]
    with i hi hr hl hb' hm' hx
  rw [← div_mul_cancel₀ ε hN.ne']
  exact hi _ _ hr _ N hN.le hl hb' hm' hx

theorem Quiet.strong (hq : Quiet m r l) (hu : ∀ i, m.u i = 64*a i)
    (h : Control a m.β l γ) (ha : Tendsto a atTop atTop)
    (hm : Tendsto (fun n => (a n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0))
    (hγ : γ ≤ 95/32) (hε : 0 < ε) : ∀ᶠ i in atTop, Strong (m.β i) 128 (l i) (a i) ε := by
  obtain ⟨C,hC,hb⟩ := h.power.coarsen hγ
  have hd : 0 < ε / 2 / C := by positivity
  obtain ⟨b,K,M,_,hK,hM,h₁⟩ := Truncate.norm_bound hd
  filter_upwards [hq.tested hu h ha hm (show 0 < ε / 2 / M by positivity),m.rows,
    ha.eventually_ge_atTop b,h.reader K (by omega),hb K (by omega)]
    with i hi hr ha' h₂ h₃
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  refine (h₁ _ _ hr _ _ h₂ _ _ _ ha' le_rfl (by positivity) hi h₃).weaken ?_
  rw [Real.rpow_neg hK'.le]
  have hp : 0 < (K:ℝ)^(95/32:ℝ) := by positivity
  exact le_of_eq (by field_simp; norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
