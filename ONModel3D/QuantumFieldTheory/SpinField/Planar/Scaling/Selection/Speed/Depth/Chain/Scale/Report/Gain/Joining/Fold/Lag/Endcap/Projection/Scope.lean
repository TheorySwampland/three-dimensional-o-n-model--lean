module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix a common precision for all admissible starting diameters at a prescribed scalar distance. -/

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

open Locality (start)
open Meet (PositiveScale depth)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ} {w P : ℕ → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {G ε M B J : ℝ}

def Span (lo : ℕ → ℕ) (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction) : Prop :=
  ∀ k : ℕ, ∀ G ≥ (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ C : ℕ in atTop, ∃ σ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ M ≥ (0:ℝ), ∀ D ≥ 1,
    ∀ᶠ s in l,
      let j := Meet.depth w D s
      let S := domain m (C*j)
      ∀ hb : Baseline U s (-(j:ℤ)), ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ c : Site, (width m:ℝ)^(lo j) ≤ ‖c‖ → ‖c‖ ≤ exp (G*j) →
      ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
        let Q := table hb S x
        let Z := Relay.center Q ((Relay.Truncate.cut k (exp (σ*j)) ∘ V s j x y) ∘ crop hv)
        Reading (C := C) (j := j) hν hc Q N k c ε H M Z

def Scope (K : Channel (width m) A) (U : ℤ → Reference.Expansion ℕ A X)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (s n N n₀ k i : ℕ) (G ε σ B Z M : ℝ) : Prop :=
  exp (G*j) + ((j^2:ℕ):ℝ) ≤ Relay.Layout.size m n ∧
  ∀ hb : Baseline U s (-(j:ℤ)), ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ d ≥ n₀, Placed m N n d 0 → ∀ (R : ℝ), 1 ≤ R → (d:ℝ) ≤ R → ∀ c : Site,
    (width m:ℝ)^i ≤ ‖c‖ → 16*(d:ℝ) ≤ ‖c‖ → ‖c‖ ≤ exp (G*j) →
    ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ domain m n, ∀ W ≥ (1:ℝ),
      let Q := table hb (domain m n) x
      let F := (Relay.Truncate.cut k (exp (σ*j)) ∘ V x y) ∘ crop hv
      ∀ Y : (↥(domain m n) → A) → Direction,
        Locality.Packed K Q n N k (Arm.test ε k j) ↑(TreeJet.Layout.inner m (n^N) d 0)
          Y (exp (B*j)) (exp (-Z*j)) W →
        testNorm k 1 (Q.law (Y * Relay.center Q F)) ≤
          exp (4*ε*j)*W*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-M*j)

variable [Nonempty A]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem scope (lo : ℕ → ℕ) (hν : IsFreeBoundaryState betaChi ν) (hm : 1 < width m)
    (hw : PositiveScale l w) (hr : Meet.Weight.Room l w P T) (hp : Production l T K U)
    (hs : Span lo hν hc l w U V)
    (k : ℕ) (hG : 0 ≤ G) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ N ≥ 3, ∃ n₀ : ℕ, ∀ᶠ C : ℕ in atTop, 1 ≤ C ∧ ∃ σ > (0:ℝ), ∃ Z ≥ (0:ℝ),
    ∀ D ≥ 1, ∀ᶠ s in l,
      let j := depth w D s
      Scope (j := j) K U (V s j) s (C*j) N n₀ k (lo j) G ε σ B Z M := by
  obtain ⟨D₀,_,Y,_,n₀,_,N₀,_,ha⟩ := Gap.available hν hp hc
  obtain ⟨N₁,hs⟩ := hs k G hG
  let N := max 3 (max N₀ N₁)
  have hN : 3 ≤ N := le_max_left _ _
  refine ⟨N,hN,n₀,?_⟩
  filter_upwards [hs N (le_max_of_le_right (le_max_right ..)) ε he,Locality.volume hm G]
    with C hc₀ ⟨hC,hsize⟩
  obtain ⟨σ,hσ,A,hA,hs⟩ := hc₀
  let H := max (B+2) A
  have hH : 0 ≤ H := hA.trans (le_max_right ..)
  let Z := Gap.demand k G (M+2*H+2) B
  have hZ : 0 ≤ Z := by unfold Z Gap.demand; positivity
  refine ⟨hC,σ,hσ,Z,hZ,?_⟩
  intro D hD
  have ht := Fee.visiting hw hr hD
  have hj := Whitney.Read.depth_top hw hD
  have hctx := ha N (le_max_of_le_right (le_max_left ..)) C hC k ε he.1 Z
  filter_upwards [hj.eventually hsize,ht.eventually hctx,
    ht.eventually (Density.Pairing.result hν hp hc hC N k he.1 hH M),
    hj.eventually (Gap.margin he.1 he.2 (Gap.budget D₀ Y k^(k+1))),
    hs (M+2*H+2) (by positivity) D hD]
    with s hv hctx hp ⟨hlo,hhi⟩ hs j
  refine ⟨hv,?_⟩
  intro hb x y hx hy d hd u R hR hr₀ c hstart hgate hpos hmove W hW Q F X hx₀
  have hbox : ‖c‖ ≤ Relay.Layout.size m (C*j) :=
    hpos.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hv)
  have hsup : Supports (C := C) (j := j) ν hc Q N n₀ k ε (exp (-Z*j)) D₀ Y :=
    fun P hP hQ _ => hctx hb x hx P hP hQ
  exact estimate (Q := Q) (F := F) (A₀ := A) (H := H) (hν := hν)
    he.1 hG hM hB (le_max_left ..) (le_max_right ..) hW hlo hhi
    (hp hb x hx) hsup u hd hR hr₀ hgate hpos hbox (hs hb x y hx hy c hstart hpos hmove) hx₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
