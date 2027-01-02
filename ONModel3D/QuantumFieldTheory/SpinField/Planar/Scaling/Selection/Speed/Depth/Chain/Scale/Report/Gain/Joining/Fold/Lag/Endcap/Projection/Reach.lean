module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Cut

/-! Apply the uniform distant cut on the actual depth window containing the ordinary measurement box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j C k : ℕ} {c : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Meet (PositiveScale depth)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ} {w P : ℕ → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {G ε M B J : ℝ}

def Reached (K : Channel (width m) A) (U : ℤ → Reference.Expansion ℕ A X)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (s C N k : ℕ) (G ε σ J B Z M : ℝ) : Prop :=
  Placed m N (C*j) (Locality.start m j) 0 ∧
  exp (G*j) + ((j^2:ℕ):ℝ) ≤ Relay.Layout.size m (C*j) ∧
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ (R : ℝ), 1 ≤ R → (Locality.start m j:ℝ) ≤ R → ∀ c : Site,
    (200:ℝ)^(2*(k+1))*R ≤ ‖c‖ → ‖c‖ ≤ exp (G*j) →
    ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ domain m (C*j), ∀ n : ℕ,
      let Q := table hb (domain m (C*j)) x
      Cut (C := C) (j := j) K Q N k n c ε J B Z M R
        ((Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘ crop hv)

variable [Nonempty A]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem reach (hν : IsFreeBoundaryState betaChi ν) (hm : 1 < width m)
    (hw : PositiveScale l w) (hr : Meet.Weight.Room l w P T) (hp : Production l T K U)
    (hs : Scalar hν hc l w U V)
    (k : ℕ) (hG : 0 ≤ G) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hJ : 1 ≤ J) :
    ∃ N ≥ 3, ∀ᶠ C : ℕ in atTop, 1 ≤ C ∧ ∃ σ > (0:ℝ), ∃ Z ≥ (0:ℝ),
    ∀ D ≥ 1, ∀ᶠ s in l,
      let j := depth w D s
      Reached (j := j) K U (V s j) s C N k G ε σ J B Z M := by
  obtain ⟨N,hN,n₀,h₀⟩ := scope id hν hm hw hr hp hs k hG he hM hB
  refine ⟨N,hN,?_⟩
  filter_upwards [h₀] with C ⟨hC,σ,hσ,Z,hZ,ha⟩
  refine ⟨hC,σ,hσ,Z,hZ,?_⟩
  intro D hD
  have hj := Whitney.Read.depth_top hw hD
  filter_upwards [hj.eventually (Locality.placed hm hC (show 1 ≤ N by omega) n₀),
    ha D hD] with s ⟨hd,u⟩ hv j
  refine ⟨u,hv.1,?_⟩
  intro hb x y hx hy R hR hr₀ c hfar hpos hmove n
  exact Scope.cut hv he.1.le hJ u hd hb x y hx hy hR hr₀ hfar hpos hmove n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
