module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Disk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A shorter prefix suffices at each fixed order. Only the microscopic letter errors are compared, with no separate formal activity jets. -/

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

set_option maxHeartbeats 1200000 in
theorem Funded.rate [MeasurableSingletonClass A] (h : Funded m H T s)
    (g : Geometry m H r u δ) (ha : ∀ N, ∀ z ∈ ball (0:ℂ) s, Smooth (T N) z)
    (hd : ∀ N, (T N).Disk η K) (hA : Aligned m T)
    (ht : Tube T τ) (hts : τ ≤ s) : CauchyRate T := by
  intro p k
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  obtain ⟨C,d,hC,hD,hv⟩ := hA k
  obtain ⟨q,γ,hq⟩ := pick_cutoff (loss m H (p+k) k) hD hc
  obtain ⟨ρ,hρ,hρ',_,hb⟩ := cut_radius ht.positive hB hq.rate
  obtain ⟨R,hR,hR',h₁,h₂⟩ := cut_radius hρ hB hc
  obtain ⟨L,hL⟩ := Attach.initial_count (capacity H) p k
  let E := L * (baseCost k (cap k η K) * C)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (baseCost_pos k (le_max_left ..)).le hC.le)
  refine ⟨2*(B/R^k)+E,γ/2,half_pos hq.rate,?_⟩
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop q,hv,space_eventually g k]
    with N hN hl hA hh n hn l hℓ i hi f hf
  obtain ⟨M,hm,hp,hf⟩ := hf
  have hsp := hh n hn (N/q) (Nat.div_le_self ..)
  obtain ⟨y,z,hy,hz,hm'⟩ := cut_pair g (h₀ N hN) (h₀ l (hN.trans hℓ)) (hd N) (hd l)
    hB hc' (ha N) (ha l) (hA l hℓ) hL hsp (Nat.div_le_self ..) hℓ hn hm
    (by omega) hf hρ (hρ'.le.trans hts) hi
  have hs' := scaled_reads (zero_le_one.trans hB) hρ.le n hf
  have hr (j : ℕ) := (ht.regular j hs').mono (ball_subset_ball hρ'.le)
  refine recover_error hq.rate hb (by positivity : 0 ≤ 2*(B/R^k)+E)
    (by have := hq.count; omega : n+1 ≤ N) ?_
  refine hq.compare (loss_one ..) hl hB hc hE (hr N) (hr l) hy hz hR hR' h₁ h₂ hi ?_
  refine hm'.trans_eq ?_
  unfold E
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
