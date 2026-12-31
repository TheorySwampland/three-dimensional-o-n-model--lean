module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite and complete arms use the same angular increment,
tip size and source state. Each side of the line incurs three
reverse charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set Metric Loop.Time
open Strong.Hinge (Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {R L Y : Set ℂ} {l s C b : ℝ}

local notation "𝓜" => planeNet G.net

def RingCost (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l s C : ℝ) : Prop :=
  let W := fan (left l)
  chargeAt x (M ((bottom ∩ W) ∩ roof)) (M (roof ∩ W))
    (M (observer (left l) (chip l) (gap s))) ≤ ENNReal.ofReal ((10^25*log (exp 1/(gap s/4)))*C)

def price (l s C : ℝ) := (10^70*C)*cost l s

theorem Scale.price_nonneg (h : Scale l s) (hc : 0 ≤ C) : 0 ≤ price l s C :=
  mul_nonneg (by positivity) h.positive.le

theorem Scale.full_bound (h : Scale l s) (hc : 0 ≤ C) :
    ENNReal.ofReal (4*angle l s/turn) * ENNReal.ofReal ((10^25*log (exp 1/(gap s/4)))*C) ≤
      ENNReal.ofReal (price l s C) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (by have := h.angle_pos; positivity) turn_pos.le)]
  exact ENNReal.ofReal_le_ofReal (h.budget hc)

theorem Scale.first_bound (h : Scale l s) (hc : 0 ≤ C) :
    Pivot.fare turn (gap s) (angle l s) b C ≤
      ENNReal.ofReal (price l s C) + ENNReal.ofReal b := by
  have hp := gap_pos s
  have hh : gap s ≤ exp 1 := by
    linarith only [h.gap_small,h.chip_small,Real.add_one_le_exp 1]
  have he : 0 ≤ log (exp 1/gap s) := log_nonneg ((le_div_iff₀ hp).mpr (by rwa [one_mul]))
  have hi : log (exp 1/gap s) ≤ log (exp 1/(gap s/4)) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (exp_pos _).le
      (by positivity) (by linarith only [hp]))
  refine add_le_add (le_trans ?_ (h.full_bound hc)) le_rfl
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num : (10:ℝ)^15 ≤ 10^25) hi he (by norm_num)) hc)) bot_le

variable [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (ha : Disk.Rotation.Axial G ξ)
    (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic ((planeNet G.net) M) G.vacuum)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) (planeNet G.net) C)
    (hf : RingCost (ξ T) (planeNet G.net) l s C)
    (hp : Paid (ξ T) (planeNet G.net) (ratio*l) (thickness (16*s)) 0 b)

include q v hr hg ha hc hC hf hp

theorem remaining (p : Slot l s Y) (p' : Slot l s (swap (right l) '' Y))
    (ho : IsOpen R) (hy : IsOpen Y) (hd : Disjoint R Y)
    (hR : R ⊆ bottom) (hh : bottom \ closure Y ⊆ R) :
    chargeAt (ξ T) (𝓜 (R ∩ bridge l)) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (price l s C) + (ENNReal.ofReal b + ENNReal.ofReal b) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hn : (pole (right l):ℂ) ∉ R := fun h => pole_out _ (hR h)
  rw [swap_charge hg v (right l) (ho.inter (bridge_open _)) ho hy inter_subset_left hR p.excludes]
  have h := p'.arc hR hh hd
  refine (h.charge (b := b) q v hr hg ha hc (swap_open _ (ho.inter (bridge_open _))
    (fun h => hn h.1)) (swap_open _ ho hn) (swap_open _ hy p.excludes) (fan_open _)
    (fan_rim m (left_mem p.size.length.1).1) ⟨p.size.chip_pos,p.size.chip_small⟩
    (gap_pos _) p.size.gap_small ?_).trans ?_
  · rw [show chip l/2 = ratio*l by unfold chip; ring,
      show 4*gap s = thickness (16*s) by unfold gap; ring]
    exact hp
  unfold RingCost at hf
  exact add_le_add ((mul_le_mul_of_nonneg_left hf bot_le).trans (p.size.full_bound hC)) le_rfl

include hu in
theorem side (p : Slot l s Y) (p' : Slot l s (swap (right l) '' Y))
    (ho : IsOpen R) (hy : IsOpen Y) (hd : Disjoint R Y)
    (hR : R ⊆ bottom) (hh : bottom \ closure Y ⊆ R) (hb : 0 ≤ b) :
    chargeAt (ξ T) (𝓜 (R ∩ core l)) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (2*price l s C + 3*b) := by
  have h₁ := (p.local_price q v hr hc hC hu ho hy hd hR hh hp).trans (p.size.first_bound hC)
  have h₂ := remaining q v hr hg ha hc hC hf hp p p' ho hy hd hR hh
  have hi := q.planar.isotone (inter_subset_inter_right R (bridge_disk l))
  refine (chargeAt_subadditive v.unit (q.planar.locality hd) hi
    (q.planar.isotone inter_subset_left)).trans ((add_le_add h₁ h₂).trans ?_)
  have hprice := p.size.price_nonneg hC
  rw [← ENNReal.ofReal_add hprice hb,← ENNReal.ofReal_add hb hb,
    ← ENNReal.ofReal_add hprice (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
