module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Follow one actual chain with both costs. Every cut pays the replacement constant and every step to the next radius receives the contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

open Mobius.Table (coef clean_mono clean_tab inner_ball inner_mono cut mark run)
open Mobius.Table.Power (Works)
open Eliminate (low Label)
variable {a b P A₀ : ℝ} {m n : ℕ} {sys : Letter.Packet.Field.Radial.System Q Δ}


variable {b : ℕ}

theorem chain (hk : Works m k hν S p Q Δ A₀ b) (h : Correction hν S p Q Δ k H)
    (hH : 1 ≤ H) (hb : 1 ≤ b) (hR : 0 < R) (hm : 0 ≤ M) (hmn : M ≤ N)
    (hT : T ∈ Clean (Ball c (R*unit))) (hM : Moved hν S p Q Δ T c (R*unit) M)
    (hN : Replaced hν S p Q T (Ball c (R*unit)) N) (n : ℕ) :
    let U := run (normalizedKernel Q) Δ k b c R (n+1) T
    let r := R * (b:ℝ)^n * unit
    U ∈ Clean (Ball c r) ∧
      Moved hν S p Q Δ U c r (A₀*((((b:ℝ)⁻¹)^m)^n * M)) ∧
      Replaced hν S p Q U (Ball c r) (H^(n+1)*N) := by
  have h₁ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₂ : 0 < (b:ℝ) := zero_lt_one.trans_le h₁
  let q := ((b:ℝ)⁻¹)^m
  have hq : 0 < q := pow_pos (inv_pos.mpr h₂) _
  have hq' : q ≤ 1 := pow_le_one₀ (inv_pos.mpr h₂).le (inv_le_one_of_one_le₀ h₁)
  have hl (n : ℕ) : q^n*M ≤ H^n*N := by
    refine (mul_le_of_le_one_left hm (pow_le_one₀ hq.le hq')).trans ?_
    exact hmn.trans (le_mul_of_one_le_left (hm.trans hmn) (one_le_pow₀ hH))
  let U n := run (normalizedKernel Q) Δ k b c R n T
  let r n := R * (b:ℝ)^n * unit
  have hh (n : ℕ) : U n ∈ Clean (Ball c (r n)) ∧
      Moved hν S p Q Δ (U n) c (r n) (q^n*M) ∧
      Replaced hν S p Q (U n) (Ball c (r n)) (H^n*N) := by
    induction n with
    | zero =>
      simp only [U,run,r,pow_zero,one_mul,mul_one]
      exact ⟨hT,hM,hN⟩
    | succ n ih =>
      have hp := mul_pos hR (pow_pos h₂ n)
      obtain ⟨h₁',_,h₂'⟩ := Table.Power.mark_moved hk hp ih.1 ih.2.1
      have h₃ := h hp (hl n) ih.1 ih.2.1 ih.2.2
      have he : r (n+1) = R*(b:ℝ)^n*(b*unit) := by unfold r; ring
      have hs : Ball c (r n) ⊆ Ball c (r (n+1)) := by
        rw [he]
        exact Table.ball_mono (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left Table.unit_pos.le h₁) hp.le)
      rw [← he] at h₂'
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact ⟨clean_mono hs h₁',h₂',h₃.mono hs le_rfl⟩
  have hp := mul_pos hR (pow_pos h₂ n)
  obtain ⟨ha,hu,hw⟩ := hh n
  obtain ⟨hi,ho,_⟩ := Table.Power.mark_moved hk hp ha hu
  have ht := h hp (hl n) ha hu hw
  rw [pow_succ' H,mul_assoc H]
  exact ⟨hi,ho,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
