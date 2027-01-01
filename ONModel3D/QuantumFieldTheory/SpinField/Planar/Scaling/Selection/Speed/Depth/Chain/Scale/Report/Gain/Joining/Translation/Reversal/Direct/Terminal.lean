module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Prepared
import Mathlib.Tactic.Positivity

/-! The last packet estimate suffices on a common disk, independently of the volume at earlier layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}


open Normalize (Restores)
variable {G : ℂ → Finset Site → ℂ} {g : Finset Site → ℂ}
    {L D₀ a κ : ℝ} {A : Type} [MeasurableSpace A]

def Terminal (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ)
    (G : ℂ → Finset Site → ℂ) (t : ℂ) (L D₀ : ℝ) : Prop :=
  ∀ T ∈ packets H (labels H U (N+1)), T ≠ ∅ →
    ‖relay m H U (G t) N T‖ ≤ ∏ X ∈ T, lastCost L D₀ N t X

theorem Terminal.end_of_small {K : ℝ} (h : Terminal m H U N G t L D₀)
    (geo : Geometry m H r u δ) (hg : Restores (U 1) t G g)
    (hc : Cheap H L D₀ a s) (ht : ‖t‖ ≤ s)
    (hu : ((U (N+1)).card:ℝ) ≤ K)
    (hs : exp (c*N)*(K*(Precision.Count.fee H 3*(L*(1/4)^(N+1)*s))) ≤ Real.log (3/2)) :
    End m H U N (read g) t (lastCost L D₀ N t) c := by
  refine ⟨fun _ => norm_nonneg _,?_,fun T hd he => ?_⟩
  · rw [← mul_sum]
    have hL := hc.unit
    have hf := Precision.Count.fee_pos H 3
    have hs₀ := (norm_nonneg _).trans ht
    exact (mul_le_mul_of_nonneg_left ((hc.last geo.positive.le ht (U (N+1)) N).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))) (Real.exp_pos _).le).trans hs
  rw [restored geo hg hd]
  exact h T hd he

theorem prepare_terminal (geo : Geometry m H r u δ) (h : Cheap H L D₀ a s)
    (hk : 0 < κ) (hc : c ≤ Real.log 2) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Z : Tilt A) (U : ℕ → Finset Site), Packet.Plain m H U N Z →
      (U (N+1)).card ≤ K →
      ∀ t ∈ ball (0:ℂ) s, ∀ G : ℂ → Finset Site → ℂ, G t ∅ = 1 →
      ∀ g, Restores Z.zone t G g → Terminal m H U N G t L D₀ →
      Prepared m H U N Z t g L D₀ κ c := by
  filter_upwards [final_small H L s K c hc] with N hs Z U hp hu t ht G he g hg hT
  have ht' : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
  exact ⟨geo.positive.le,hp,hg.empty.symm.trans he,h.tariff geo.positive.le ht,hk,
    hT.end_of_small geo (by rw [hp.start]; exact hg) h ht' (Nat.cast_le.mpr hu) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
