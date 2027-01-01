module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Sample

/-! Compare the actual first and second rows on their common panel. Use the
physical detector equality to iterate before taking scalar coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference MeasureTheory Asymptotics NonGaussian
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Meet (PositiveScale window)
open Recovery.Letter (Word)
open Actual.Update (Layers)
open Jet (Fields Laws Solvers)
open Word.Arm (Sampling)
open Selection.Letter.Packet.Field (Model)
open Ancestor.Shift.Scale (Rapid radius)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {m L : ℕ} {ν : ProbabilityMeasure Ω} {ε κ δ : ℝ} {l g : Filter ℕ}
    {α y w : ℕ → ℝ} {R S a j : ℕ → ℕ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {μ : Schedule}
    {D : Detector A X} {hκ : 0 < κ} {f : ℕ → Layers A}
    {Q : FieldLaw 2} {Δ : ℝ} {V : Model Q Δ m A}
    {u : ∀ t, Sampling X (t+1)} {b : Solvers (fun i => chain Z (a i)) S X}
    {ρ : ℝ} {Y : Fields X (fun i => chain Z (a i))} {F : Laws A X S}
    (hν : IsFreeBoundaryState betaChi ν) (W : Physical.System ν V g Z D ε L)
    (h : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hz : ∀ i, Lower (Z i) κ) (hh : ∀ i, Homogeneous (Z i))
    (had : Bridge.TracedAdmits ν ε δ)
    (hd : ComparisonData ν V.interior V.U.letter r V.q g Z D ε δ hκ μ w f)
    (z : Jet.Series g R V.U.letter V.interior hκ (q := fun i => chain Z (a i))
      (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D W.sites h.floor u b ρ Y F)
    (hv : Lower V.q κ) (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m)

include hν W h hz hh had hd z hv ho hm

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem observation (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g)
    (ha : PositiveScale l α) (hy : PositiveScale l y) (hp : Rapid l α y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (Neighbor.next j s):ℝ))
    (n k B : ℕ) (hn : 3 ≤ n) (hk : n+5 ≤ k) (x : ℕ → X)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) :
    ∀ᶠ s in l, Interpolation.Sample D R F k n (y s) (j s) (radius α B s) (x s) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨route,env,H,G,T,H',G',T',u₁,u₂,he⟩ :=
    Neighbor.place W h hz hh had hd z hj hj' hy hr hr' hx (show 0 < k by omega)
  obtain ⟨p,d,_,ht⟩ := cost W route hv ho hm env (uniform hν had) u₁ u₂
    (hs₀ := Neighbor.floor h.floor j) (he.mono fun _ hu => hu.1)
    (show 4 ≤ n+1 by omega) (by omega)
  have hpanel := Interpolation.panel ha hy hp (S := Neighbor.panel S j) env.panel B d
  have hpair := polynomial_pair (y := y) z (h.hr.eventually (eventually_ge_atTop 1)) hj hj' k
  filter_upwards [he,ht,hpanel,hpair,hy.pos] with s he ht hs hc hy' v t hv m' hm' f' hf'
  rw [he.2.1,he.2.2] at ht
  rw [← hc x v t hv]
  exact Interpolation.tested _ _ ht hy' (Interpolation.restrict hy' hs.2 hm')
    (hm'.trans hs.1) f' hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
