module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Together
import Mathlib.Tactic.Positivity
/-! The canonical moving jet agrees with the finite coefficient surface up to one scalar and an exponentially small moment error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open MeasureTheory NonGaussian
open Update.Ring (input Step Physical)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η δ D : ℝ} {m n k : ℕ}

open Meet.Taylor (table)
open Feedback (summed)
open Real (exp)

theorem result (h : Physical ν η) (m n k : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {N : ℕ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
        (j : ℕ) (ht : Step ν hc (q j) (q (j+1)) η)
        (Y : Jet.Field q) (F : Jet.Law A N) {D : ℝ},
        1 ≤ D → (∀ i ≤ n, Decays (q j) (levels n k) δ D (Jet.layers hκ hq Y i j)) →
        ∀ s, ∃ b : ℝ, Moment (table (q (j+1)) (positive (hq (j+1)) hκ) (box s)) k
          (C*D^(n+1)*exp (-(c*s))) (fun x =>
            partialWord (canon (positive (hq (j+1)) hκ)
              (advance ht.homogeneous (positive (hq j) hκ) ht.push (Y n j) +
                summed (q (j+1)) (Jet.source hc hκ hq Y F n j).1)) s x -
            Node.surface hc (positive (hq j) hκ) (fun i => Jet.layers hκ hq Y i j) n s x - b) := by
  obtain ⟨c,hc,C,hC,hb⟩ := decay h m n k hk hδ
  refine ⟨min δ c,lt_min hδ hc,(box m).card+C,by positivity,?_⟩
  intro A _ _ _ _ K q κ N hi hκ hq j ht Y F D hD hY s
  have hG := hb hi (positive (hq j) hκ) (positive (hq (j+1)) hκ) ht hD hY
  obtain ⟨b,he⟩ := panel hi (positive (hq j) hκ) (positive (hq (j+1)) hκ)
    ht.homogeneous ht.push hk hδ hc (V := Y n j) ((hY n le_rfl).mono (level_le n k) le_rfl le_rfl) hG
  refine ⟨b,?_⟩
  rw [source,surface]
  refine (he s).mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (Nat.succ_ne_zero n))
    (Nat.cast_nonneg _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
