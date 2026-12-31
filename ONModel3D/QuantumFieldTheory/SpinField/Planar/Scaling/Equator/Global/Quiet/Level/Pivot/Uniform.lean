module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same frame estimate pays every step of a pivot sweep. Below
the separation scale use the prepared source directly. Above that
scale open the collar and pay for the two displaced endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Set MeasureTheory Filter
open Loop.Time
open Strong.Opening (frameCharge)
open Strong.Edge (Sides Measures)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {N U Y : Set ℂ} {c : ℂ} {a : Circle}
    {b s C Δ : ℝ} {M : Set ℂ → VonNeumannAlgebra H} {F : ℝ → ℝ}
    {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

def Uniform (x : H) (M : Set ℂ → VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ {N : Set ℂ} {c : ℂ} {d : ℝ} {Y : Set ℂ} (g : Collar.Pair N c d),
    g.cross.points.Nonempty → ‖c‖ ≤ 3 → d ≤ 1 → Seam M (frontier N) →
    IsOpen Y → Y ⊆ closedBall c (d/4) → Disjoint N Y →
    frameCharge x M N (ball c d) Y ≤ ENNReal.ofReal C

def Transverse (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let m := T^(1/(3-Δ))
    let b := m^(-τ)
    Uniform (ξ T) (planeNet G.net) (C*(m*b)^36)

theorem Uniform.chart_step {d : ℝ} {Z : VonNeumannAlgebra H}
    (h : Uniform x 𝓜 C) (m : Seamless 𝓜) (v : Vacuum x)
    (g : Collar.Pair N c d) (hn : g.cross.points.Nonempty) (hc : ‖c‖ ≤ 3) (hs : d ≤ 1) (hr : Seam 𝓜 (frontier N))
    (ho : IsOpen U) (hi : N ⊆ U) (hy : U \ closure N ⊆ closedBall c (d/4))
    (hz : Apart (𝓜 U) Z) (hf : Apart Z (𝓜 (ball c d))) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ ENNReal.ofReal C := by
  have hp := g.size
  refine (frame_control m v g.opened ho isOpen_ball hi hr
    (Refined.Cell.disk m c (by positivity)) hz hf isBounded_ball
    (hy.trans (closedBall_subset_ball (by linarith only [hp])))).trans ?_
  exact h g hn hc hs hr (ho.sdiff isClosed_closure) hy
    (disjoint_left.mpr fun _ hn hu => hu.2 (subset_closure hn))

theorem Uniform.step {Z : VonNeumannAlgebra H}
    (h : Uniform x 𝓜 C) (m : Seamless 𝓜) (v : Vacuum x)
    (hn : Sides N c a s) (hc : ‖c‖ ≤ 3) (hs : 24*s ≤ 1) (hr : Seam 𝓜 (frontier N))
    (ho : IsOpen U) (hi : N ⊆ U) (hy : U \ closure N ⊆ closedBall c (6*s))
    (hz : Apart (𝓜 U) Z) (hf : Apart Z (𝓜 (ball c (24*s)))) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ ENNReal.ofReal C := by
  obtain ⟨g,hg⟩ := Collar.sides_pair hn
  exact h.chart_step m v g hg hc hs hr ho hi (by
    rwa [show 24*s/4 = 6*s by ring]) hz hf

variable [TopologicalSpace.SeparableSpace H]

theorem uniform (q : Lower.Source G τ V) (v : Vacuum x)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (hb : 0 < b) (he : Strong.Estimates x 𝓜 48 b 1)
    (hC : 0 ≤ C) (hp : Measures x 𝓜 (10^14) b (1/100000) 2 C) :
    Uniform x 𝓜 (3+2*C) := by
  intro N c d Y g hn hx hs hr ho hy hd
  rcases le_total d (10^14*b) with ht|ht
  · exact (hp (hx.trans (by norm_num)) ht ⟨g⟩ ho hy hd).trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hC]))
  have h : Collar.Wide g b := ⟨hb,ht,hs,hx,hn⟩
  simpa only [mul_one] using h.bound q v hc hr zero_le_one he hC hp ho hy hd

theorem transverse (q : Lower.Source G τ V) (hc : Corner.Circles G)
    (hv : ∀ T, Vacuum (ξ T)) (hn : Strong.Narrow G ξ F Δ)
    (he : Strong.Edge.Priced G ξ F Δ) (hΔ : Δ < 3) : Transverse G ξ F Δ := by
  obtain ⟨L,hL,he⟩ := he (10^14) (1/100000) (by norm_num) (by norm_num) 2
  refine ⟨3+2*L,by positivity,fun τ hτ => ?_⟩
  have ht := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hb := (tendsto_rpow_neg_atTop hτ.1).comp ht
  filter_upwards [hn 48 τ (by norm_num) hτ 0,he τ hτ,
    ht.eventually (eventually_ge_atTop 1),hb.eventually_lt_const zero_lt_one] with T hn' he' hm hu
  intro m b
  have hm' : 1 ≤ m := hm
  have hp := zero_lt_one.trans_le hm'
  have hb' : 0 < b := Real.rpow_pos_of_pos hp _
  have hh : 1 ≤ m*b := by
    have hi := Real.one_le_rpow hm' (sub_nonneg.mpr hτ.2.le)
    rwa [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one] at hi
  have hs : Strong.Estimates (ξ T) 𝓜 48 b 1 := by simpa only [pow_zero,div_one] using hn' b le_rfl hu.le
  have hC : 0 ≤ L*(m*b)^36 := by positivity
  have hi : Uniform (ξ T) 𝓜 (3+2*(L*(m*b)^36)) := uniform q (hv T) (Strong.Chord.cyclic q hc) hb' hs hC he'
  intro N c d Y g h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact (hi g h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans
    (ENNReal.ofReal_le_ofReal (by linarith only [one_le_pow₀ hh (n := 36)]))

open Critical Critical.Interaction NonGaussian

theorem actual {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P Transverse := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hv := Strong.narrow hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have he := Strong.Edge.actual hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hg := Corner.circles hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact transverse q hg (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..))
    hv he (by linarith only [(prepare_dimension hν hS hp hP hd).2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
