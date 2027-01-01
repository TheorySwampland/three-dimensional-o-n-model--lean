module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Aligned
import Mathlib.Tactic.Positivity

/-! Retain the common prefix on both launches while charging all later attachments separately in their original volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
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

set_option maxHeartbeats 1000000 in
theorem cut_pair [MeasurableSingletonClass A] (g : Geometry m H r u δ)
    (ht : PaidAt m H Z N p s B c) (ht' : PaidAt m H Z' N' p s B c)
    (hd : Z.Disk η K) (hd' : Z'.Disk η K) (hB : 1 ≤ B) (hc : c ≤ log 2 / 4)
    (hz : ∀ z ∈ ball (0:ℂ) s, Smooth Z z) (hz' : ∀ z ∈ ball (0:ℂ) s, Smooth Z' z)
    (h : CommonBase Z Z' (central m N 1) k E) (hL : Count H p k L)
    (hv : Space m H k N n ℓ) (hl : ℓ ≤ N) (hN : N ≤ N') (hn : 8*n ≤ N)
    (hm : M ⊆ Translation.window n) (hp : M.card ≤ p) (hf : Reads M F)
    (hρ : 0 < ρ) (hs : ρ ≤ s) (hi : i ≤ k) :
    ∃ y y' : ℂ → ℂ, Cut ρ B c ℓ 0 (Z.mean ∅ (scaled B ρ n F)) y ∧
      Cut ρ B c ℓ 0 (Z'.mean ∅ (scaled B ρ n F)) y' ∧
      |jet y i - jet y' i| ≤ L * (loss m H (p+k) k ^ (ℓ/4) * (baseCost k (cap k η K)*E)) := by
  obtain ⟨U,ω,C,hu,hq⟩ := ht n hn M hm hp n (centered n hm) F hf ρ hρ hs
  obtain ⟨V,ω',C',hv',hq'⟩ := ht' n (hn.trans hN) M hm hp n (centered n hm) F hf ρ hρ hs
  have hb := zero_le_one.trans hB
  have hh := hq.prefix g hl (fun z h => hz z (ball_subset_ball hs h)) hb hρ 0 k
  have hh' := hq'.prefix g (hl.trans hN) (fun z h => hz' z (ball_subset_ball hs h)) hb hρ 0 k
  obtain ⟨hs₁,hu₁⟩ := hv.2 N le_rfl U hu
  obtain ⟨hs₂,hu₂⟩ := hv.2 _ hN V hv'
  have sz := hz 0 (mem_ball_self (hρ.trans_le hs))
  have sz' := hz' 0 (mem_ball_self (hρ.trans_le hs))
  have he := h.start g hd hd' sz sz' hm (scaled_reads hb hρ.le n hf) hv.1
  have ht₀ := launch_error hh hh' g hρ hi hp (fun x hx => (envelope_bounds g k n).2.2 x (hm hx))
    (envelope_bounds g k n).2.1 hs₁ hs₂ hu₁ hu₂ sz sz' (mul_nonneg
      (baseCost_pos k (le_max_left ..)).le h.error) he (hL.seed hq.positive _ hp m)
  let x := (hq.run g hl (fun z h => hz z (ball_subset_ball hs h))).build hb 0
  let y := (hq'.run g (hl.trans hN) (fun z h => hz' z (ball_subset_ball hs h))).build hb 0
  exact ⟨_,_,x.cut hc,y.cut hc,ht₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
