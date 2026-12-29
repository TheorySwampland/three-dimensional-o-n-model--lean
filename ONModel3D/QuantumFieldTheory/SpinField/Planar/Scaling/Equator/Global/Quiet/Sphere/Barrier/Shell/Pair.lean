module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor

/-! Transverse attenuation in the original weighted finite box.
The barriers are minorants of the prescribed field. Its values past
the last retained window can be arbitrarily large. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)

open Stress.Fixed.Construction.Response (mesh)
open Probe.Box (weights)
open Critical
open Collision (Window UnitFn)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W A E : Reading ↥Ω}

variable {δ : ℝ}

theorem pair (o : ↥Ω) (hR : 8 ≤ R) (hk : 1 < k) (hδ : 0 ≤ δ)
    (hs : Stock ν K k δ Ω R n) {p f g : ↥Ω → ℝ}
    (hp : 0 ≤ p) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hi : ∀ i : ↥Ω, i.val ∉ box R → f i = 0)
    (hb : ∀ i : ↥Ω, i.val ∈ box (1024^n*R) → δ ≤ p i)
    (ho : ∀ i : ↥Ω, i.val ∈ box (1024^n*R) → g i = 0) :
    Probe.Box.pair p f g ^ 2 ≤ loss k ^ n * Probe.Box.pair 0 f f * Probe.Box.pair 0 g g := by
  obtain ⟨t,H,b,_,ht,hH,_,hh,_,_,_,_,h⟩ := iterate o hR hk hδ hs
    (Finset.Subset.refl _) Finset.sdiff_subset (a := 0) le_rfl (fun _ _ => rfl) hg ho
  have hl : (fun i : ↥Ω => t i.val) ≤ p := by
    intro i
    by_cases hi : i.val ∈ box (1024^n*R)
    · exact (ht.2.1 _).trans (hb i hi)
    · simp only [ht.2.2.2 _ hi]
      exact hp i
  have hx : 0 ≤ Probe.Box.pair p f g := by
    rw [Probe.Box.pair_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hf i) (hg j)) (Current.Twist.transverse_nonneg _ _ _)
  refine (pow_le_pow_left₀ hx (Probe.Box.pair_anti (fun i => ht.1 i.val) hl hf hg) 2).trans ?_
  have hf' : Supported (inside Ω R) (Spin.probe f) :=
    Spin.supported_probe fun i hn => hi i (fun h => hn (mem_region.mpr h))
  specialize h _ (Spin.continuous_probe f) hf'
  rw [zero_add,zero_add] at h
  rw [Spin.pair o t f g]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Spin.square o hH hh hf) (pow_nonneg (loss_nonneg hk) n)) (zero_nonneg o g))

theorem sampled {u q : ℕ} {p f g : RealTest} (z : UnitFn)
    (o : ↥Ω) (hu : 0 < u) (hq : 2 ≤ q) (hr : 8 ≤ q*u)
    (hk : 1 < k) (hδ : 0 < δ)
    (hs : Stock ν K k (δ*((mesh u).val^3*(z (mesh u)).val)) Ω (q*u) n)
    (hp : Window p) (hf : Window f) (hg : Window g)
    (hi : ∀ x, 2 < ‖x‖ → f x = 0)
    (hb : ∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → δ ≤ p x)
    (ho : ∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → g x = 0) :
    let y := weights z (mesh u) Ω
    Probe.Box.pair (y p) (y f) (y g) ^ 2 ≤
      loss k ^ n * Probe.Box.pair (y 0) (y f) (y f) * Probe.Box.pair (y 0) (y g) (y g) := by
  have hz : weights z (mesh u) Ω 0 = 0 := by funext i; simp [weights]
  dsimp only
  rw [hz]
  refine pair o hr hk (mul_nonneg hδ.le
    (mul_nonneg (pow_nonneg (mesh u).property.le _) (z (mesh u)).property.le)) hs
    (Probe.Box.weights_nonneg z _ Ω hp) (Probe.Box.weights_nonneg z _ Ω hf)
    (Probe.Box.weights_nonneg z _ Ω hg) (Floor.support z hu hq hi) ?_ ?_
  · rw [← mul_assoc]
    exact Floor.value z hu hb
  · rw [← mul_assoc]
    exact Floor.zero z hu ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
