module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.PhysicalRate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Ready
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass back to the signed physical coordinate after choosing the two common disks from actual finite trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem Funded.estimates [MeasurableSingletonClass A] (h : Funded m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) (ha : ∀ N, ∀ z ∈ ball (0:ℂ) s, Smooth (T N) z)
    (hd : ∀ N, (T N).Disk η K) (hA : Aligned m T) :
    ∃ ρ : ℝ, 0 < ρ ∧ Tube T ρ ∧ CauchyRate T := by
  obtain ⟨ρ,hρ,hρ',ht⟩ := h.disk g hs ha hd
  exact ⟨ρ,hρ,ht,h.rate g ha hd hA ht (hρ'.trans (half_le_self hs.le))⟩

open Quadratic (samples Ready)

theorem signed_estimates [MeasurableSingletonClass A] (g : Geometry m H r u δ)
    (hs : 0 < s) (hη : s ≤ min η 1) (hd : ∀ N, (T N).Disk η K)
    (h : ∀ σ : ℝ, |σ| = 1 → Funded m H (samples σ T) s ∧ Aligned m (samples σ T)) :
    ∃ ε > (0:ℝ), ε ≤ η ∧ ∀ τ : ℝ, |τ| < ε → Ready T τ := by
  have he (σ : ℝ) (hσ : |σ| = 1) := (h σ hσ).1.estimates g hs
    (fun N _ hz => smooth_trial (hd N) hσ.le (ball_subset_ball hη hz))
    (fun N => Quadratic.disk hσ.le (hd N)) (h σ hσ).2
  obtain ⟨a,ha,hA,hA'⟩ := he 1 (by norm_num)
  obtain ⟨b,hb,hB,hB'⟩ := he (-1) (by norm_num)
  refine ⟨min η ((min a b/2)^2),lt_min (hd 0).pos (by positivity),min_le_left ..,?_⟩
  intro τ hτ
  have hh : |Real.sqrt (|τ|)| < min a b/2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' (by positivity)).mpr (lt_min_iff.mp hτ).2
  rcases le_total 0 τ with hp|hp
  · refine ⟨1,Real.sqrt |τ|,a,by norm_num,?_,hh.trans_le (by gcongr; exact min_le_left ..),hA,hA'⟩
    rw [Real.sq_sqrt (abs_nonneg _),one_mul,abs_of_nonneg hp]
  refine ⟨-1,Real.sqrt |τ|,b,by norm_num,?_,hh.trans_le (by gcongr; exact min_le_right ..),hB,hB'⟩
  rw [Real.sq_sqrt (abs_nonneg _),abs_of_nonpos hp,neg_one_mul,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
